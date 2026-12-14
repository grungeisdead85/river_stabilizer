-- Stabilizes map-edge river exits to eliminate vanilla walkability-thrash FPS drops.
--@ module = true
--@ enable = true
--[====[

river_stabilizer
================

Tags: fort | bugfix | fps

Detects natural map-edge river exits that oscillate across the 3/7 <-> 4/7
passability boundary (triggering constant pathfinding walkability rebuilds)
and maintains a closed-loop virtual weir on border exit tiles.

Runs automatically on loaded maps via a zero-draw overlay hook.

Usage
-----

    enable river_stabilizer
    disable river_stabilizer
    river_stabilizer status
    river_stabilizer rescan
    river_stabilizer force <5|6|off>

]====]

local overlay = require('plugins.overlay')
local repeatUtil = require('repeat-util')

local REPEAT_KEY = 'river_stabilizer_tick'
local STATE_KEY = 'river_stabilizer'

-- Tuning constants
local INLAND_RADIUS = 36        -- tiles inland scanned for river blocks and upstream supply
local BANK_RADIUS = 20          -- tiles inland monitored for z / z+1 overtopping
local BANK_CAP = 512            -- max bank guard tiles per exit cluster
local SUPPLY_PROBE_CAP = 16     -- cached inland river tiles checked before BFS fallback
local SAMPLE_TICKS = 30         -- ticks per walkable-flip sampling window
local IDLE_SAMPLE_GAP = 180     -- ticks between sample windows while MONITORING
local ACTIVE_SAMPLE_GAP = 300   -- ticks between sample windows while ACTIVE (< max_target)
local SETTLE_TICKS = 120        -- ticks to let a depth change settle before re-evaluating
local ENGAGE_FLIPS = 6          -- walkable flips in SAMPLE_TICKS to engage weir at 6/7
local ESCALATE_FLIPS = 1        -- flips still occurring below max_target to step up
local FLOOD_CHECK_TICKS = 10    -- fast interval during settle, grace, or wet banks
local FLOOD_STEADY_TICKS = 50   -- relaxed interval once settled with dry banks
local FLOOD_STEP_GRACE = 40     -- ticks after a step-down for crest inertia to subside
local SUPPLY_CHECK_TICKS = 60   -- interval for upstream supply (dam) checks
local DAMMED_CHECK_TICKS = 120  -- interval to check if a dammed river resumed flowing
local THAW_CHECK_TICKS = 300    -- interval to check frozen exits / border thaws
local DRY_STRIKES_MAX = 3       -- consecutive dry supply checks before standing down
local FREEZE_TEMP = 10000       -- 0 C in DF temperature units

state = state or {
    enabled = false,
    user_disabled = false,
    tick = 0,
    clusters = {},
    border_watch = {},          -- border blocks holding River* or FrozenRiver at map load
    forced_target = nil,        -- optional manual override: 5, 6, or nil (auto)
    is_river = nil,
    is_river_ramp = nil,
    is_frozen_river = nil,
    outward_mask = nil,         -- tiletype -> bitmask of outward borders (1=N,2=S,4=W,8=E)
    floodable_tt = nil,
}

local DIR_N, DIR_S, DIR_W, DIR_E = 1, 2, 4, 8
local DIRS4 = {{1, 0}, {-1, 0}, {0, 1}, {0, -1}}

----------------------------------------------------------------------------------------------
-- Tiletype lookup tables (built once)
----------------------------------------------------------------------------------------------

local function init_tiletypes()
    if state.is_river then return end
    local is_river, is_ramp, is_frozen, outward, floodable = {}, {}, {}, {}, {}
    local Floor = df.tiletype_shape_basic.Floor
    local RAMP = df.tiletype_shape.RAMP

    for tt = 0, df.tiletype._last_item do
        local name = df.tiletype[tt]
        if name then
            if name == 'FrozenRiver' then
                is_frozen[tt] = true
            elseif name:find('^RiverRamp') then
                is_ramp[tt] = true
                local dir = name:match('^RiverRamp([NSEW]+)$')
                if dir then
                    local m = 0
                    if dir:find('N') then m = m | DIR_N end
                    if dir:find('S') then m = m | DIR_S end
                    if dir:find('W') then m = m | DIR_W end
                    if dir:find('E') then m = m | DIR_E end
                    outward[tt] = m
                end
            elseif name:find('^River[NSEW]+$') then
                is_river[tt] = true
                local dir = name:sub(6)
                local m = 0
                if dir:find('N') then m = m | DIR_N end
                if dir:find('S') then m = m | DIR_S end
                if dir:find('W') then m = m | DIR_W end
                if dir:find('E') then m = m | DIR_E end
                outward[tt] = m
            else
                local attrs = df.tiletype.attrs[tt]
                if attrs then
                    local s = attrs.shape
                    local basic = df.tiletype_shape.attrs[s].basic_shape
                    if basic == Floor or s == RAMP then
                        floodable[tt] = true
                    end
                end
            end
        end
    end

    state.is_river = is_river
    state.is_river_ramp = is_ramp
    state.is_frozen_river = is_frozen
    state.outward_mask = outward
    state.floodable_tt = floodable
end

----------------------------------------------------------------------------------------------
-- Native buffer lifecycle for fast memcmp walkable-flip sampling
----------------------------------------------------------------------------------------------

local function free_clusters()
    for _, cl in ipairs(state.clusters) do
        for _, rb in ipairs(cl.river_blocks or {}) do
            if rb.raw_buf then
                df.delete(rb.raw_buf)
                rb.raw_buf = nil
            end
        end
    end
    state.clusters = {}
    state.border_watch = {}
end

local function make_river_block(blk)
    local rb = {
        blk = blk,
        flags = blk.flags,
        walkable = blk.walkable,
        mask = {},
        raw_buf = nil,
        raw_addr = nil,
        raw_bytes = 0,
        primed = false,
    }
    local ok, bytes, addr = pcall(function() return df.sizeof(blk:_field('walkable')) end)
    if ok and bytes == 512 and addr then
        rb.raw_buf = df.new('uint8_t', 512)
        rb.raw_addr = addr
        rb.raw_bytes = 512
    end
    return rb
end

----------------------------------------------------------------------------------------------
-- Helpers
----------------------------------------------------------------------------------------------

local function pos_key(x, y, z) return (z * 4096 + x) * 4096 + y end
local function block_key(bx, by, z) return (z * 1024 + bx) * 1024 + by end

local function side_label(mask)
    local p = {}
    if mask & DIR_N ~= 0 then p[#p + 1] = 'N' end
    if mask & DIR_S ~= 0 then p[#p + 1] = 'S' end
    if mask & DIR_W ~= 0 then p[#p + 1] = 'W' end
    if mask & DIR_E ~= 0 then p[#p + 1] = 'E' end
    return table.concat(p, '/')
end

local function border_mask_of(wx, wy, mx, my)
    local m = 0
    if wy <= 1 then m = m | DIR_N end
    if wy >= my - 1 then m = m | DIR_S end
    if wx <= 1 then m = m | DIR_W end
    if wx >= mx - 1 then m = m | DIR_E end
    return m
end

local function has_upstream_supply(cl)
    local is_riv, is_ramp = state.is_river, state.is_river_ramp

    -- Zero-allocation fast path: check cached upstream river probe tiles first.
    local probes = cl.supply_probes
    for i = 1, #probes do
        local p = probes[i]
        local d = p.desig
        if d.flow_size >= 5 and not d.liquid_type then
            local tt = p.tt_col[p.y]
            if (is_riv[tt] or is_ramp[tt]) and p.occ.building == 0 then
                return true
            end
        end
    end

    -- Fallback BFS only if all probe tiles dropped below 5/7 (e.g., narrowed/diverted channel).
    local map = df.global.world.map
    local mx, my = map.x_count - 1, map.y_count - 1
    local z = cl.z
    local visited = {}
    local qx, qy, qd = {}, {}, {}
    local head, tail = 1, 0

    for _, e in ipairs(cl.edge_tiles) do
        local k = e.wx * 4096 + e.wy
        if not visited[k] then
            visited[k] = true
            tail = tail + 1
            qx[tail], qy[tail], qd[tail] = e.wx, e.wy, 0
        end
    end

    local block_cache = {}
    local function get_blk(x, y)
        local bk = (x // 16) * 1024 + (y // 16)
        local b = block_cache[bk]
        if b == nil then
            b = dfhack.maps.getTileBlock(x, y, z) or false
            block_cache[bk] = b
        end
        return b or nil
    end

    while head <= tail do
        local cx, cy, cd = qx[head], qy[head], qd[head]
        head = head + 1
        if cd < INLAND_RADIUS then
            for i = 1, 4 do
                local nx, ny = cx + DIRS4[i][1], cy + DIRS4[i][2]
                if nx >= 0 and ny >= 0 and nx <= mx and ny <= my then
                    local nk = nx * 4096 + ny
                    if not visited[nk] then
                        visited[nk] = true
                        local b = get_blk(nx, ny)
                        if b then
                            local lx, ly = nx % 16, ny % 16
                            local tt = b.tiletype[lx][ly]
                            if (is_riv[tt] or is_ramp[tt]) and b.occupancy[lx][ly].building == 0 then
                                local d = b.designation[lx][ly]
                                if not d.liquid_type and d.flow_size > 0 then
                                    local nd = cd + 1
                                    if nd >= 4 and d.flow_size >= 5 then
                                        return true
                                    end
                                    tail = tail + 1
                                    qx[tail], qy[tail], qd[tail] = nx, ny, nd
                                end
                            end
                        end
                    end
                end
            end
        end
    end

    return false
end

----------------------------------------------------------------------------------------------
-- Map border scan & exit cluster construction
----------------------------------------------------------------------------------------------

local function build_cluster(seed_tiles, z, side_mask)
    local is_riv, is_ramp, floodable = state.is_river, state.is_river_ramp, state.floodable_tt
    local map = df.global.world.map
    local mx, my, mz = map.x_count - 1, map.y_count - 1, map.z_count - 1

    for _, e in ipairs(seed_tiles) do
        local b, x, y = e.blk, e.x, e.y
        e.desig = b.designation[x][y]
        e.occ = b.occupancy[x][y]
        e.tt_col = b.tiletype[x]
        e.temp_col = b.temperature_1[x]
    end

    local cl = {
        z = z,
        side = side_mask,
        edge_tiles = seed_tiles,
        river_blocks = {},
        bank_groups = {},       -- grouped by map_block: { flags, tiles = { { desig, above_desig }, ... } }
        bank_count = 0,
        supply_probes = {},     -- cached river tiles at dist >= 4 for zero-alloc supply checks
        mode = 'MONITORING',    -- MONITORING | ACTIVE | FROZEN | DAMMED | BACKOFF
        target = 0,
        max_target = 6,
        sampling = false,
        sample_left = 0,
        sample_flips = 0,
        last_flips = 0,
        next_sample_tick = state.tick + 1,
        settle_until = 0,
        dry_strikes = 0,
        flood_warn = 0,
        flood_events = 0,
        bank_water = 0,
        flood_grace_until = 0,
        flood_rebaseline = false,
        next_supply_tick = state.tick + SUPPLY_CHECK_TICKS,
        next_flood_tick = state.tick + FLOOD_CHECK_TICKS,
        next_thaw_tick = state.tick + THAW_CHECK_TICKS,
    }

    local visited = {}
    local rb_seen, bank_seen, bank_group_map = {}, {}, {}
    local qx, qy, qd = {}, {}, {}
    local head, tail = 1, 0

    local function add_river_block(b)
        if not b then return end
        local bk = block_key(b.map_pos.x // 16, b.map_pos.y // 16, b.map_pos.z)
        if not rb_seen[bk] then
            rb_seen[bk] = true
            cl.river_blocks[#cl.river_blocks + 1] = make_river_block(b)
        end
    end

    local function try_add_bank(x, y, bz)
        if cl.bank_count >= BANK_CAP then return end
        if x < 0 or y < 0 or x > mx or y > my or bz < 0 or bz > mz then return end
        local k = pos_key(x, y, bz)
        if bank_seen[k] then return end
        bank_seen[k] = true
        local b = dfhack.maps.getTileBlock(x, y, bz)
        if not b then return end
        local lx, ly = x % 16, y % 16
        local tt = b.tiletype[lx][ly]
        if not floodable[tt] then return end
        local desig = b.designation[lx][ly]
        if desig.flow_size > 0 then return end
        local above_desig = nil
        if bz + 1 <= mz then
            local above = dfhack.maps.getTileBlock(x, y, bz + 1)
            if above then
                above_desig = above.designation[lx][ly]
                if above_desig.flow_size > 0 then return end
            end
        end
        local bk = block_key(b.map_pos.x // 16, b.map_pos.y // 16, bz)
        local grp = bank_group_map[bk]
        if not grp then
            grp = { flags = b.flags, tiles = {} }
            bank_group_map[bk] = grp
            cl.bank_groups[#cl.bank_groups + 1] = grp
        end
        grp.tiles[#grp.tiles + 1] = { desig = desig, above_desig = above_desig }
        cl.bank_count = cl.bank_count + 1
    end

    for _, e in ipairs(seed_tiles) do
        local k = e.wx * 4096 + e.wy
        if not visited[k] then
            visited[k] = true
            add_river_block(e.blk)
            tail = tail + 1
            qx[tail], qy[tail], qd[tail] = e.wx, e.wy, 0
        end
    end

    while head <= tail do
        local cx, cy, cd = qx[head], qy[head], qd[head]
        head = head + 1

        if cd <= BANK_RADIUS then
            try_add_bank(cx, cy, z + 1)
            for i = 1, 4 do
                local nx, ny = cx + DIRS4[i][1], cy + DIRS4[i][2]
                try_add_bank(nx, ny, z + 1)
                try_add_bank(nx, ny, z)
            end
        end

        if cd < INLAND_RADIUS then
            for i = 1, 4 do
                local nx, ny = cx + DIRS4[i][1], cy + DIRS4[i][2]
                if nx >= 0 and ny >= 0 and nx <= mx and ny <= my then
                    local nk = nx * 4096 + ny
                    if not visited[nk] then
                        visited[nk] = true
                        local b = dfhack.maps.getTileBlock(nx, ny, z)
                        if b then
                            local lx, ly = nx % 16, ny % 16
                            local tt = b.tiletype[lx][ly]
                            if is_riv[tt] or is_ramp[tt] then
                                add_river_block(b)
                                local nd = cd + 1
                                if nd >= 4 and #cl.supply_probes < SUPPLY_PROBE_CAP then
                                    cl.supply_probes[#cl.supply_probes + 1] = {
                                        desig = b.designation[lx][ly],
                                        occ = b.occupancy[lx][ly],
                                        tt_col = b.tiletype[lx],
                                        y = ly,
                                    }
                                end
                                tail = tail + 1
                                qx[tail], qy[tail], qd[tail] = nx, ny, nd
                            end
                        end
                    end
                end
            end
        end
    end

    return cl
end

function rescan()
    init_tiletypes()
    free_clusters()
    if not dfhack.isMapLoaded() then return 0 end

    local map = df.global.world.map
    local mx, my = map.x_count - 1, map.y_count - 1
    local bx_max, by_max = map.x_count_block - 1, map.y_count_block - 1
    local is_riv, is_ramp, is_frozen, outward = state.is_river, state.is_river_ramp, state.is_frozen_river, state.outward_mask

    local by_z = {}
    local watch_seen = {}

    for _, b in ipairs(map.map_blocks) do
        local bx, by, z = b.map_pos.x // 16, b.map_pos.y // 16, b.map_pos.z
        if bx == 0 or by == 0 or bx == bx_max or by == by_max then
            local px, py = b.map_pos.x, b.map_pos.y
            local has_any_river = false
            for lx = 0, 15 do
                local wx = px + lx
                for ly = 0, 15 do
                    local wy = py + ly
                    local bmask = border_mask_of(wx, wy, mx, my)
                    if bmask ~= 0 then
                        local tt = b.tiletype[lx][ly]
                        if is_frozen[tt] then
                            has_any_river = true
                        elseif is_riv[tt] or is_ramp[tt] then
                            has_any_river = true
                            local omask = outward[tt] or 0
                            if (bmask & omask) ~= 0 then
                                local zlist = by_z[z]
                                if not zlist then zlist = {}; by_z[z] = zlist end
                                zlist[wx * 4096 + wy] = {
                                    blk = b, x = lx, y = ly, wx = wx, wy = wy,
                                    side = bmask & omask,
                                }
                            end
                        end
                    end
                end
            end
            if has_any_river then
                local wk = block_key(bx, by, z)
                if not watch_seen[wk] then
                    watch_seen[wk] = true
                    state.border_watch[#state.border_watch + 1] = b
                end
            end
        end
    end

    for z, tile_map in pairs(by_z) do
        local grouped = {}
        for k, entry in pairs(tile_map) do
            if not grouped[k] then
                grouped[k] = true
                local group = {entry}
                local smask = entry.side
                local head = 1
                while head <= #group do
                    local cur = group[head]
                    head = head + 1
                    for dx = -2, 2 do
                        for dy = -2, 2 do
                            local nk = (cur.wx + dx) * 4096 + (cur.wy + dy)
                            local nb = tile_map[nk]
                            if nb and not grouped[nk] then
                                grouped[nk] = true
                                group[#group + 1] = nb
                                smask = smask | nb.side
                            end
                        end
                    end
                end
                state.clusters[#state.clusters + 1] = build_cluster(group, z, smask)
            end
        end
    end

    table.sort(state.clusters, function(a, b)
        if a.z ~= b.z then return a.z > b.z end
        return #a.edge_tiles > #b.edge_tiles
    end)

    return #state.clusters
end

----------------------------------------------------------------------------------------------
-- Per-tick closed-loop controller
----------------------------------------------------------------------------------------------

local function cluster_has_unfrozen_exit(cl)
    local is_riv, is_ramp = state.is_river, state.is_river_ramp
    local edges = cl.edge_tiles
    for i = 1, #edges do
        local e = edges[i]
        local tt = e.tt_col[e.y]
        if (is_riv[tt] or is_ramp[tt]) and e.temp_col[e.y] > FREEZE_TEMP then
            return true
        end
    end
    return false
end

local function prime_walkable_sample(cl)
    local memcmp, memmove = dfhack.internal.memcmp, dfhack.internal.memmove
    for _, rb in ipairs(cl.river_blocks) do
        if not rb.primed or not rb.raw_buf or memcmp(rb.raw_buf, rb.raw_addr, rb.raw_bytes) ~= 0 then
            if rb.raw_buf then memmove(rb.raw_buf, rb.raw_addr, rb.raw_bytes) end
            local walk, m = rb.walkable, rb.mask
            for x = 0, 15 do
                local col = walk[x]
                local base = x * 16
                for y = 0, 15 do m[base + y] = col[y] > 0 end
            end
            rb.primed = true
        end
    end
end

local function step_walkable_sample(cl)
    local flips = 0
    local memcmp, memmove = dfhack.internal.memcmp, dfhack.internal.memmove

    for _, rb in ipairs(cl.river_blocks) do
        local flags = rb.flags
        local active = flags.update_liquid or flags.update_liquid_twice
        if not rb.primed then
            if rb.raw_buf then memmove(rb.raw_buf, rb.raw_addr, rb.raw_bytes) end
            local walk, m = rb.walkable, rb.mask
            for x = 0, 15 do
                local col = walk[x]
                local base = x * 16
                for y = 0, 15 do m[base + y] = col[y] > 0 end
            end
            rb.primed = true
        elseif active then
            local changed = true
            if rb.raw_buf then
                changed = (memcmp(rb.raw_buf, rb.raw_addr, rb.raw_bytes) ~= 0)
                if changed then memmove(rb.raw_buf, rb.raw_addr, rb.raw_bytes) end
            end
            if changed then
                local walk, m = rb.walkable, rb.mask
                for x = 0, 15 do
                    local col = walk[x]
                    local base = x * 16
                    for y = 0, 15 do
                        local w = col[y] > 0
                        if w ~= m[base + y] then
                            m[base + y] = w
                            flips = flips + 1
                        end
                    end
                end
            end
        end
    end
    return flips
end

-- Returns true if banks show active water (keeps flood checks on the fast cadence).
local function check_flood_guard(cl)
    local wet_tiles, deep_tiles, water_sum, max_depth = 0, 0, 0, 0
    local groups = cl.bank_groups
    for i = 1, #groups do
        local g = groups[i]
        local fl = g.flags
        if fl.update_liquid or fl.update_liquid_twice then
            local tiles = g.tiles
            for j = 1, #tiles do
                local bt = tiles[j]
                local d = bt.desig
                local f = d.flow_size
                if f > 0 and not d.liquid_type then
                    local ad = bt.above_desig
                    if not (ad and ad.flow_size > 0) then
                        wet_tiles = wet_tiles + 1
                        water_sum = water_sum + f
                        if f >= 2 then deep_tiles = deep_tiles + 1 end
                        if f > max_depth then max_depth = f end
                    end
                end
            end
        end
    end

    if wet_tiles < 2 and deep_tiles < 1 then
        cl.flood_warn = 0
        cl.bank_water = water_sum
        cl.flood_rebaseline = false
        return wet_tiles > 0
    end

    local severe = (max_depth >= 4)
    if not severe then
        if state.tick < cl.flood_grace_until then
            return true
        end
        if cl.flood_rebaseline then
            cl.bank_water = water_sum
            cl.flood_rebaseline = false
            cl.flood_warn = 0
            return true
        end
    end

    if severe or water_sum > cl.bank_water then
        cl.flood_warn = cl.flood_warn + 1
        if cl.flood_warn >= 2 then
            cl.flood_warn = 0
            cl.flood_events = cl.flood_events + 1
            cl.bank_water = water_sum
            cl.flood_grace_until = state.tick + FLOOD_STEP_GRACE
            cl.flood_rebaseline = true
            if cl.target > 4 then
                cl.target = cl.target - 1
                cl.max_target = cl.target
                cl.settle_until = state.tick + SETTLE_TICKS
                cl.sampling = false
                cl.next_sample_tick = cl.settle_until
            else
                cl.target = 0
                cl.max_target = 0
                cl.mode = 'BACKOFF'
                cl.sampling = false
            end
        end
    else
        cl.flood_warn = 0
        if water_sum < cl.bank_water then
            cl.bank_water = water_sum
        end
    end
    return true
end

local function clamp_exit(cl, target)
    local is_riv, is_ramp = state.is_river, state.is_river_ramp
    local edges = cl.edge_tiles
    for i = 1, #edges do
        local e = edges[i]
        local d = e.desig
        if d.flow_size < target then
            local tt = e.tt_col[e.y]
            if (is_riv[tt] or is_ramp[tt]) and e.temp_col[e.y] > FREEZE_TEMP
                    and e.occ.building == 0 and not d.liquid_type then
                d.flow_size = target
            end
        end
    end
end

-- Thaw watch for maps with no exit clusters. Only fires on a tile rescan() would
-- actually turn into a cluster: an outward-facing River/RiverRamp on the border
-- strip, now above freezing. Checking every River tile in the block (inland ones
-- included) let a warm inland tile trigger a full map_blocks rescan that built
-- zero clusters, so the same rescan repeated every THAW_CHECK_TICKS forever.
local function check_border_thaw()
    local is_riv, is_ramp, outward = state.is_river, state.is_river_ramp, state.outward_mask
    local map = df.global.world.map
    local mx, my = map.x_count - 1, map.y_count - 1
    for _, b in ipairs(state.border_watch) do
        local px, py = b.map_pos.x, b.map_pos.y
        for x = 0, 15 do
            local tt_col = b.tiletype[x]
            local temp_col = b.temperature_1[x]
            for y = 0, 15 do
                -- Same border strip and outward test rescan() uses to seed clusters
                local bmask = border_mask_of(px + x, py + y, mx, my)
                if bmask ~= 0 then
                    local tt = tt_col[y]
                    if (is_riv[tt] or is_ramp[tt]) and (bmask & (outward[tt] or 0)) ~= 0
                            and temp_col[y] > FREEZE_TEMP then
                        rescan()
                        return
                    end
                end
            end
        end
    end
end

local function on_tick()
    if not state.enabled or not dfhack.isMapLoaded() then return end
    state.tick = state.tick + 1
    local t = state.tick

    if #state.clusters == 0 then
        if #state.border_watch > 0 and t % THAW_CHECK_TICKS == 0 then
            check_border_thaw()
        end
        return
    end

    for _, cl in ipairs(state.clusters) do
        if state.forced_target then
            cl.mode = 'ACTIVE'
            cl.target = state.forced_target
            clamp_exit(cl, cl.target)
        elseif cl.mode == 'BACKOFF' then
            -- Stood down due to bank overtopping; stays off until rescan
        elseif cl.mode == 'FROZEN' then
            if t >= cl.next_thaw_tick then
                cl.next_thaw_tick = t + THAW_CHECK_TICKS
                if cluster_has_unfrozen_exit(cl) then
                    cl.mode = 'MONITORING'
                    cl.dry_strikes = 0
                    cl.next_sample_tick = t + 10
                end
            end
        elseif cl.mode == 'DAMMED' then
            if t >= cl.next_supply_tick then
                cl.next_supply_tick = t + DAMMED_CHECK_TICKS
                if not cluster_has_unfrozen_exit(cl) then
                    cl.mode = 'FROZEN'
                elseif has_upstream_supply(cl) then
                    cl.mode = 'MONITORING'
                    cl.dry_strikes = 0
                    cl.next_sample_tick = t + 10
                end
            end
        else
            if cl.mode == 'ACTIVE' then
                clamp_exit(cl, cl.target)

                if t >= cl.next_flood_tick then
                    local wet = check_flood_guard(cl)
                    local fast = wet or t < cl.settle_until or t < cl.flood_grace_until
                    cl.next_flood_tick = t + (fast and FLOOD_CHECK_TICKS or FLOOD_STEADY_TICKS)
                end

                if cl.mode == 'ACTIVE' and t >= cl.next_supply_tick then
                    cl.next_supply_tick = t + SUPPLY_CHECK_TICKS
                    if not cluster_has_unfrozen_exit(cl) then
                        cl.mode = 'FROZEN'
                        cl.target = 0
                        cl.sampling = false
                    elseif has_upstream_supply(cl) then
                        cl.dry_strikes = 0
                    else
                        cl.dry_strikes = cl.dry_strikes + 1
                        if cl.dry_strikes >= DRY_STRIKES_MAX then
                            cl.mode = 'DAMMED'
                            cl.target = 0
                            cl.sampling = false
                            cl.next_supply_tick = t + DAMMED_CHECK_TICKS
                        end
                    end
                end
            end

            local needs_sample = (cl.mode == 'MONITORING')
                or (cl.mode == 'ACTIVE' and cl.target < cl.max_target)
            if needs_sample and t >= cl.settle_until then
                if not cl.sampling and t >= cl.next_sample_tick then
                    if not cluster_has_unfrozen_exit(cl) then
                        cl.mode = 'FROZEN'
                        cl.target = 0
                    else
                        cl.sampling = true
                        cl.sample_left = SAMPLE_TICKS
                        cl.sample_flips = 0
                        prime_walkable_sample(cl)
                    end
                elseif cl.sampling then
                    cl.sample_flips = cl.sample_flips + step_walkable_sample(cl)
                    cl.sample_left = cl.sample_left - 1
                    if cl.sample_left <= 0 then
                        cl.sampling = false
                        cl.last_flips = cl.sample_flips
                        if cl.mode == 'MONITORING' then
                            if cl.sample_flips >= ENGAGE_FLIPS and cl.max_target >= 4 and has_upstream_supply(cl) then
                                cl.mode = 'ACTIVE'
                                cl.target = math.min(6, cl.max_target)
                                cl.dry_strikes = 0
                                cl.flood_warn = 0
                                cl.bank_water = 0
                                cl.flood_grace_until = 0
                                cl.flood_rebaseline = false
                                cl.settle_until = t + SETTLE_TICKS
                                cl.next_sample_tick = cl.settle_until
                                cl.next_supply_tick = t + SUPPLY_CHECK_TICKS
                                cl.next_flood_tick = t + FLOOD_CHECK_TICKS
                            else
                                cl.next_sample_tick = t + IDLE_SAMPLE_GAP
                            end
                        elseif cl.mode == 'ACTIVE' then
                            if cl.sample_flips >= ESCALATE_FLIPS and cl.target < cl.max_target then
                                cl.target = cl.target + 1
                                cl.settle_until = t + SETTLE_TICKS
                                cl.next_sample_tick = cl.settle_until
                            else
                                cl.next_sample_tick = t + ACTIVE_SAMPLE_GAP
                            end
                        end
                    end
                end
            end
        end
    end
end

----------------------------------------------------------------------------------------------
-- Public API & Lifecycle
----------------------------------------------------------------------------------------------

function isEnabled()
    return state.enabled
end

function enable()
    state.enabled = true
    state.user_disabled = false
    state.forced_target = nil
    repeatUtil.cancel(REPEAT_KEY)
    if dfhack.isMapLoaded() then
        rescan()
        repeatUtil.scheduleEvery(REPEAT_KEY, 1, 'ticks', on_tick)
    end
end

function disable()
    state.enabled = false
    state.user_disabled = true
    state.forced_target = nil
    repeatUtil.cancel(REPEAT_KEY)
    free_clusters()
end

function set_force(target)
    state.forced_target = target
end

function print_status()
    print(('river_stabilizer: %s%s'):format(
        state.enabled and 'ENABLED' or 'DISABLED',
        state.forced_target and (' (FORCED target=%d/7)'):format(state.forced_target) or ''
    ))
    if not dfhack.isMapLoaded() then
        print('  No map loaded.')
        return
    end
    if #state.clusters == 0 then
        print(('  No active river exits detected (%d frozen/watched border blocks).'):format(#state.border_watch))
        return
    end
    for i, cl in ipairs(state.clusters) do
        local active_rb = 0
        for _, rb in ipairs(cl.river_blocks) do
            if rb.flags.update_liquid or rb.flags.update_liquid_twice then
                active_rb = active_rb + 1
            end
        end
        print(('  #%d z=%d side=%s | mode=%s target=%d/7 (max %d) | edge=%d blocks=%d(%d act) banks=%d | flips=%d/%dt floods=%d'):format(
            i, cl.z, side_label(cl.side), cl.mode, cl.target, cl.max_target,
            #cl.edge_tiles, #cl.river_blocks, active_rb, cl.bank_count,
            cl.last_flips, SAMPLE_TICKS, cl.flood_events
        ))
    end
end

dfhack.onStateChange[STATE_KEY] = function(event)
    if event == SC_MAP_UNLOADED or event == SC_WORLD_UNLOADED then
        repeatUtil.cancel(REPEAT_KEY)
        free_clusters()
    elseif event == SC_MAP_LOADED and state.enabled then
        rescan()
        repeatUtil.scheduleEvery(REPEAT_KEY, 1, 'ticks', on_tick)
    end
end

----------------------------------------------------------------------------------------------
-- Zero-draw overlay bootstrap (auto-loads & enables by default on existing saves)
----------------------------------------------------------------------------------------------

RiverStabilizerAuto = defclass(RiverStabilizerAuto, overlay.OverlayWidget)
RiverStabilizerAuto.ATTRS{
    desc = 'Auto-enables River Stabilizer on loaded forts to prevent river exit FPS drops.',
    default_enabled = true,
    viewscreens = {'dwarfmode', 'dungeonmode'},
    fullscreen = true,
    overlay_onupdate_max_freq_seconds = 5,
}

function RiverStabilizerAuto:overlay_onenable()
    if not state.enabled then enable() end
end

function RiverStabilizerAuto:overlay_ondisable()
    if state.enabled then disable() end
end

function RiverStabilizerAuto:overlay_onupdate()
    if not state.enabled and not state.user_disabled and dfhack.isMapLoaded() then
        enable()
    end
end

OVERLAY_WIDGETS = {auto = RiverStabilizerAuto}

if dfhack_flags.module then return end

----------------------------------------------------------------------------------------------
-- CLI handling (always delegates to the module environment shared with the overlay)
----------------------------------------------------------------------------------------------

local mod = reqscript('river_stabilizer')
local args = {...}
local cmd = args[1]

if dfhack_flags.enable then
    if dfhack_flags.enable_state then
        mod.enable()
        mod.print_status()
    else
        mod.disable()
        print('river_stabilizer: disabled.')
    end
elseif cmd == 'enable' then
    mod.enable()
    mod.print_status()
elseif cmd == 'disable' then
    mod.disable()
    print('river_stabilizer: disabled.')
elseif cmd == 'rescan' then
    local n = mod.rescan()
    print(('river_stabilizer: rescanned (%d exit cluster(s) found).'):format(n))
    mod.print_status()
elseif cmd == 'force' then
    local v = args[2]
    if v == 'off' or v == 'auto' or not v then
        mod.set_force(nil)
        print('river_stabilizer: returned to automatic control.')
    else
        local num = tonumber(v)
        if num == 5 or num == 6 then
            mod.set_force(num)
            print(('river_stabilizer: forcing target=%d/7 on all exit clusters.'):format(num))
        else
            qerror('Usage: river_stabilizer force <5|6|off>')
        end
    end
    mod.print_status()
elseif cmd == 'status' or not cmd then
    mod.print_status()
else
    qerror('Usage: river_stabilizer [enable|disable|status|rescan|force <5|6|off>]')
end