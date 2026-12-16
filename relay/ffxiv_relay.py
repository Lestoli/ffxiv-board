#!/usr/bin/env python3
"""
FFXIV Mechanics Board relay
---------------------------
Listens on port 49002 for combat lines from your game tool and posts them to the
shared board (Firebase), so everyone on the board sees each pull live.

Accepts the lines over any of:  UDP,  plain TCP (one line per message / newline),
or HTTP POST (body = one or more lines).

  combat_start line   ->  creates a new slide "Pull #N" in the Pulls section
  cast / effect lines ->  creates a shape at the in-game position, named after the attack
  Footprints plugin   ->  JSON lines with party positions, jobs and debuffs; recorded into the
                          current pull (boards/<board>/tracks/<pull>) while you are in combat.
                          It also says which duty you're in: each pull is filed under a fight named
                          after the duty (made the first time), and the arena centre is worked out
                          from where the party stands (snapping to (100,100) / (0,0) when close).

Run:   python ffxiv_relay.py
       python ffxiv_relay.py --board savage-p2      (same as #b=savage-p2 on the website)
       python ffxiv_relay.py --types effect          (only resolved hits, no cast telegraphs)
       python ffxiv_relay.py --dry-run               (print what would be sent; post nothing)

Only needs Python 3.8+ (no extra packages).
"""
import argparse, http.client, json, math, queue, re, socket, socketserver, ssl, sys, threading, time

PHASE_GAP_S = 8          # nothing targetable this long, then something is again = new phase (ultimates)
TRACK_FLUSH_S = 0.5      # how often recorded movement is posted to the board (live viewers see it this quickly)

DB_HOST = "ffxiv-diagram-default-rtdb.firebaseio.com"

DEFAULT_ARENA = {"shape": "circle", "radius": 20, "cx": 100, "cy": 100, "margin": 4, "bg": "#070d1f",
                 "floor": "#1a2b5c", "floor2": "#0d1838", "edge": "#5fd3ff", "grid": True, "gridStep": 1,
                 "rings": True, "spokes": True, "cardinals": True, "clip": True, "snap": 0.5, "showTitle": True}

# Game "cast type" (shape) codes -> board shapes
CIRCLE = {2, 5, 6, 7}
CONE = {3, 13}
LINE = {4, 8, 12}
DONUT = {10}
CROSS = {11}

COLORS = {"cast": "#ff8a2b", "effect": "#ff3b3b"}
HIT_RE = __import__("re").compile(r"(\d+)/([^/|,]+)/([A-Z]{3})/(\d+)")


def num(v, d=0.0):
    try:
        return float(v)
    except (TypeError, ValueError):
        return d


def r2(v):
    return round(v, 2)


def heading_to_rot(h):
    """Game heading (radians, 0 = south, +pi/2 = east) -> board rotation (degrees, 0 = north, clockwise)."""
    deg = 180.0 - math.degrees(h)
    return r2(((deg + 180) % 360 + 360) % 360 - 180)


class Board:
    def __init__(self, args):
        self.args = args
        self.base = f"/boards/{args.board}"
        self.q = queue.Queue()
        self.lock = threading.RLock()
        self.pull_n = 0
        self.slide = None
        self.slide_t0 = 0
        self.z = 0
        self.seq = 0
        self.cast_dir = {}          # (source id, action id) -> (time ms, aim, facing) of a cast aimed away from the caster's facing
        self.conn = None
        self.rconn = None
        self.iconn = None   # Overhead requests run on their own connection (different thread)
        self.fight_name = ""
        # Footprints (party positions / debuffs)
        self.roster = {}          # entityId -> [name, job, jobId, role]
        self.cur_status = {}      # entityId -> latest debuff list
        self.trk = None           # recording buffer for the current pull
        self.trk_msgs = 0
        self.zone = None          # (territoryId, "Duty name") from Footprints
        self.enemies = {}         # latest enemy list from Footprints: eid -> (x, y, radius, targetable, name)
        self.boss = None          # (name, x, y) of the current pull's boss
        self.me = None            # party centre right now (for picking the nearest boss)
        self.bbox = None          # [minx, miny, maxx, maxy] of everyone's positions this pull
        self.last_arena = None    # (fight, slide, arena) of the latest pull, for Overhead
        self.phases = []          # current pull's arena changes [{from, arena}]
        self.seg = None           # after the party is moved somewhere else mid-pull: {t0, from, bbox, n}
        # boss phases of the current pull (ultimates): start of phase 2, 3, ... in seconds
        self.bph = {"starts": [], "last": set(), "seen": set(), "gap": None}
        self.prev_me = None       # (rel_ms, x, y) last party centre, to spot those moves
        self.fight = None         # fight doc the current pull belongs to
        self.arena = None         # current pull slide's arena (dict)
        self.ctr = [0.0, 0.0, 0]  # running sum of party-average positions this pull
        self.ctr_set = None       # (cx, cy) last written
        if not args.dry_run:
            f = self._active_fight()
            self.fight_name = (f or {}).get("name", "")
            self.pull_n = self._max_existing_pull((f or {}).get("id", ""))
        threading.Thread(target=self._writer, daemon=True).start()
        threading.Thread(target=self._track_timer, daemon=True).start()

    # ---------- firebase REST ----------
    def _request(self, method, path, body=None, read=False, attr=None):
        attr = attr or ("rconn" if read else "conn")
        for attempt in range(3):
            try:
                if getattr(self, attr) is None:
                    setattr(self, attr, http.client.HTTPSConnection(DB_HOST, timeout=60, context=ssl.create_default_context()))
                conn = getattr(self, attr)
                data = None if body is None else json.dumps(body, separators=(",", ":"))
                conn.request(method, path + ".json", body=data, headers={"Content-Type": "application/json"})
                r = conn.getresponse()
                txt = r.read().decode("utf-8", "replace")
                if r.status >= 400:
                    print(f"  ! Firebase {r.status}: {txt[:200]}")
                    return None
                return json.loads(txt) if txt else None
            except Exception as e:  # reconnect and retry
                setattr(self, attr, None)
                if attempt == 2:
                    print(f"  ! Could not reach the board: {e}")
                time.sleep(0.4 * (attempt + 1))
        return None

    def _max_existing_pull(self, fight=""):
        slides = self._request("GET", self.base + "/slides", read=True) or {}
        return max([int(s.get("pull") or 0) for s in slides.values()
                    if isinstance(s, dict) and s.get("kind") == "pull" and (s.get("fight") or "") == fight] or [0])

    def _pick_boss(self):
        """The boss being pulled: the targetable enemy with the biggest hitbox (bosses are 4y+,
        trash much smaller), nearest to you on a tie. None if only small enemies are around."""
        best = None
        for eid, (x, y, rad, tg, nm) in self.enemies.items():
            if not tg or rad < 4:
                continue
            key = (round(rad, 1), -math.hypot(x - self.me[0], y - self.me[1]) if self.me else 0)
            if best is None or key > best[0]:
                best = (key, nm, x, y)
        return (best[1], best[2], best[3]) if best else None

    def _fight_for_zone(self):
        """The fight for what you're pulling: per duty AND per boss, so a dungeon with several
        bosses in one instance (Criterion, Chaotic, normal dungeons) gets one fight per boss.
        Named "<duty> - <boss>"; pulls with no boss-sized enemy go under "<duty> - Trash".
        Without zone info (Footprints not running) or with --no-auto-fight: the active fight."""
        if self.args.no_auto_fight or not self.zone or self.args.dry_run:
            return None if self.args.dry_run else self._active_fight()
        tid, duty = self.zone
        self.boss = self._pick_boss()
        boss = self.boss[0] if self.boss else "Trash"
        slug = re.sub(r"[^a-z0-9]+", "-", boss.lower()).strip("-") or "boss"
        fid = f"zone-{tid}-{slug}"
        fights = self._request("GET", self.base + "/fights", read=True) or {}
        if isinstance(fights.get(fid), dict):
            return fights[fid]
        # older single-fight-per-duty entries: reuse while there's only ever been one boss here
        old = fights.get(f"zone-{tid}")
        if isinstance(old, dict) and not any(k.startswith(f"zone-{tid}-") for k in fights):
            old = dict(old, id=f"zone-{tid}")
            return old
        now = int(time.time() * 1000)
        order = max([num(f.get("order")) for f in fights.values() if isinstance(f, dict)] or [0]) + 1
        # first guess until the pull has run a bit: halfway between the boss (far side) and the
        # party (entrance side), which is usually close to the middle
        if self.boss and self.me:
            cx, cy = (self.boss[1] + self.me[0]) / 2, (self.boss[2] + self.me[1]) / 2
        elif self.boss:
            cx, cy = self.boss[1], self.boss[2]
        else:
            cx, cy = self.args.cx, self.args.cy
        f = {"id": fid, "name": f"{duty} - {boss}", "order": order, "createdAt": now, "activeAt": now,
             "territory": tid, "boss": boss, "auto": True,
             "arena": dict(DEFAULT_ARENA, cx=round(cx), cy=round(cy), radius=self.args.radius)}
        self._request("PUT", self.base + f"/fights/{fid}", f)
        print(f"  New fight on the board: {f['name']}")
        return f

    def _active_fight(self):
        """The fight picked on the website ("+ New fight" / "Record new pulls here"): newest activeAt wins."""
        fights = self._request("GET", self.base + "/fights", read=True) or {}
        best = None
        for f in fights.values():
            if isinstance(f, dict) and (best is None or (f.get("activeAt") or 0) > (best.get("activeAt") or 0)):
                best = f
        return best

    def _writer(self):
        while True:
            kind, path, body = self.q.get()
            batch = {}
            if kind == "item":
                batch[path] = body
                deadline = time.time() + 0.15          # gather a burst of attacks into one request
                while time.time() < deadline:
                    try:
                        k2, p2, b2 = self.q.get(timeout=max(0, deadline - time.time()))
                    except queue.Empty:
                        break
                    if k2 != "item":
                        self._flush(batch); batch = {}
                        self._send(k2, p2, b2)
                        break
                    batch[p2] = b2
                self._flush(batch)
            else:
                self._send(kind, path, body)

    def _flush(self, batch):
        if not batch:
            return
        if self.args.dry_run:
            for k, v in batch.items():
                print("  [dry-run] item", k, json.dumps(v)[:300])
            return
        self._request("PATCH", self.base + "/items", batch)

    def _send(self, kind, path, body):
        if self.args.dry_run:
            print("  [dry-run]", kind, path, json.dumps(body)[:300]); return
        self._request("PUT", self.base + path, body)

    # ---------- pulls ----------
    def start_pull(self, unix_ms):
        with self.lock:
            fight = self._fight_for_zone()
            self.fight = fight
            fid = (fight or {}).get("id", "")
            self.fight_name = (fight or {}).get("name", "")
            # numbering restarts for each fight; read from the board so restarting the relay keeps counting
            self.pull_n = (self.pull_n if self.args.dry_run else self._max_existing_pull(fid)) + 1
            arena = dict((fight or {}).get("arena") or dict(DEFAULT_ARENA, cx=self.args.cx, cy=self.args.cy, radius=self.args.radius))
            self.arena, self.ctr, self.ctr_set, self.bbox = arena, [0.0, 0.0, 0], None, None
            self.seg, self.prev_me = None, None
            self.bph = {"starts": [], "last": set(), "seen": set(), "gap": None}
            sid = f"pull-{unix_ms}"
            self._flush_track()
            self.slide, self.slide_t0, self.z = sid, unix_ms, 0
            self.trk = {"sid": sid, "p": {}, "s": [], "e": {}, "em": {}, "em_sent": {}, "elast": {}, "n": 0, "last": {}, "t": time.time()}
            for eid, lst in self.cur_status.items():          # debuffs people already have at the pull
                if lst:
                    self.trk["s"].append([0, eid, lst])
            slide = {"id": sid, "title": f"Pull #{self.pull_n}", "kind": "pull", "pull": self.pull_n, "fight": fid,
                     "order": self.pull_n, "startedAt": unix_ms, "arena": arena}
            self.phases = [p for p in ((fight or {}).get("arenaPhases") or []) if isinstance(p, dict) and not p.get("phase")]
            if self.phases:
                slide["arenaPhases"] = self.phases   # arena changes during the fight (from: seconds)
            self.q.put(("slide", f"/slides/{sid}", slide))
            if isinstance((fight or {}).get("waymarks"), list):
                self._put_waymarks(sid, fight["waymarks"])
            self.last_arena = (fight, sid, arena)
            if self.roster:
                self.q.put(("put", f"/tracks/{sid}/party", self._party_doc()))
        print(f"\n=== {self.fight_name + ' - ' if self.fight_name else ''}Pull #{self.pull_n} started ===")

    def attack(self, f, line):
        typ = f[2].strip().lower()
        if typ not in self.args.types:
            return
        unix_ms = int(num(f[1], time.time() * 1000))
        with self.lock:
            if self.slide is None:
                self.start_pull(unix_ms)
        name = f[4].strip() or f"Action {f[3]}"
        shape = int(num(f[5], 0))
        length, width = num(f[7]), num(f[8])
        x, y, head = num(f[12], self.args.cx), num(f[14], self.args.cy), num(f[15])
        # Some casts point a different way from where the caster faces (e.g. E12S "The Art of Darkness":
        # the half-room cleave goes to the boss's side). The cast line carries that aim (field 15, vs the
        # caster's facing in field 16), but the effect line only has the caster's facing - so the effect
        # reuses the aim of its cast.
        key = (f[10], f[3])
        if typ == "cast" and len(f) > 16 and f[16].strip():
            d = abs((num(f[15]) - num(f[16]) + math.pi) % (2 * math.pi) - math.pi)
            if d > 0.2:
                self.cast_dir[key] = (unix_ms, num(f[15]), num(f[16]))
            else:
                self.cast_dir.pop(key, None)
        elif typ == "effect" and key in self.cast_dir and unix_ms - self.cast_dir[key][0] < 30000:
            c = self.cast_dir[key]
            if abs((head - c[2] + math.pi) % (2 * math.pi) - math.pi) < 0.15:   # effect only knows the facing: use the cast's aim
                head = c[1]
        # players hit: "id/Name/JOB/rank" entries (rank 1 = closest to the source ... 8 = farthest);
        # the first one listed is the main / intended target
        hit_list = [{"name": m.group(2), "job": m.group(3), "rank": int(m.group(4))}
                    for m in HIT_RE.finditer("|".join(f[20:]))]
        dist = str(hit_list[0]["rank"]) if hit_list else ""
        hits = ", ".join(f"{h['name']} ({h['job']}) #{h['rank']}" for h in hit_list)

        color = COLORS.get(typ, "#ffd43b")
        big = length >= 30
        it = {"x": r2(x), "y": r2(y), "color": color, "opacity": 0.14 if big else 0.42, "stroke": True}
        if shape in CIRCLE:
            it.update(type="circle", radius=r2(max(length, 0.5)))
        elif shape in CONE:
            it.update(type="cone", radius=r2(max(length, 0.5)), angle=self.args.cone, rot=heading_to_rot(head))
        elif shape in LINE:
            it.update(type="rect", length=r2(max(length, 0.5)), width=r2(width if width > 0 else 4),
                      anchor="back", rot=heading_to_rot(head))
        elif shape in DONUT:
            it.update(type="donut", outer=r2(max(length, 1)), inner=r2(max(length * self.args.donut, 0.5)))
        elif shape in CROSS:
            it.update(type="cross", length=r2(max(length, 0.5)), width=r2(width if width > 0 else 4),
                      rot=heading_to_rot(head))
        elif typ == "cast" and len(f) > 20 and num(f[20]) > 0:
            # no area (single target, e.g. a tankbuster): nothing to draw, but keep it for the cast bars
            it.update(type="circle", radius=0.5, castOnly=True, visible=False)
        else:
            print(f"  · {typ:6} {name}  (shape {shape}: single-target / no area, skipped)")
            return

        with self.lock:
            self.z += 1
            self.seq += 1
            iid = f"a{unix_ms}_{self.seq}"
            it.update(id=iid, slide=self.slide, z=self.z, name=name, visible=not it.get("castOnly"), locked=False,
                      label="", labelSize=1.5, auto=True, pinned=False, at=unix_ms,
                      ev={"type": typ, "actionId": f[3], "action": name, "shape": shape, "len": r2(length),
                          "wid": r2(width), "src": f[10], "tgt": f[18] if len(f) > 18 else "",
                          "castTime": f[20] if len(f) > 20 and num(f[20]) > 0 else "",
                          "dist": dist, "hits": hits[:400], "hitList": hit_list[:8],
                          "main": hit_list[0]["name"] if hit_list else "", "raw": line[:900]})
        self.q.put(("item", iid, it))
        rel = (unix_ms - self.slide_t0) / 1000
        print(f"  +{rel:6.1f}s {typ:6} {name:28} {it['type']:6} at ({x:.1f}, {y:.1f})")

    # ---------- Footprints: party positions / debuffs ----------
    def _party_doc(self):
        return {str(e): {"n": v[0], "job": v[1], "jid": v[2], "role": v[3]} for e, v in self.roster.items()}

    def track(self, msg):
        k, t = msg.get("k"), int(num(msg.get("t"), time.time() * 1000))
        with self.lock:
            self.trk_msgs += 1
            if self.trk_msgs == 1:
                print("  Footprints plugin connected: recording party positions and debuffs.")
            trk = self.trk
            rel = t - self.slide_t0 if trk else -1
            if k == "party":
                z = msg.get("z")
                if isinstance(z, list) and len(z) >= 2:
                    zone = (int(num(z[0])), str(z[1])[:80])
                    if zone != self.zone:
                        self.zone = zone
                        print(f"  Zone: {zone[1]} ({zone[0]})")
                roster = {}
                for m in msg.get("m") or []:
                    if isinstance(m, list) and len(m) >= 5:
                        roster[int(m[0])] = [str(m[1])[:40], str(m[2])[:4], int(num(m[3])), int(num(m[4]))]
                # merge, never drop: the plugin can briefly see only itself (party list not loaded yet,
                # zoning, cutscenes) and that must not wipe the other players' names and jobs
                if self.roster and trk:
                    roster = {**self.roster, **roster}
                if roster != self.roster:
                    self.roster = roster
                    print("  Party: " + ", ".join(f"{v[0]} ({v[1]})" for v in roster.values()))
                    if trk:
                        self.q.put(("put", f"/tracks/{trk['sid']}/party", self._party_doc()))
            elif k == "st":
                eid = int(num(msg.get("id")))
                lst = []
                for s in msg.get("s") or []:
                    if isinstance(s, list) and len(s) >= 6:   # [statusId, iconId, stacks, remaining, category, name]
                        lst.append([int(num(s[0])), int(num(s[1])), int(num(s[2])), r2(num(s[3])), int(num(s[4])), str(s[5])[:40]])
                self.cur_status[eid] = lst
                if trk and rel >= 0:
                    trk["s"].append([rel, eid, lst])
            elif k == "pos":
                pts0 = [(num(p[1]), num(p[2])) for p in (msg.get("p") or []) if isinstance(p, list) and len(p) >= 4]
                if pts0:
                    self.me = (sum(x for x, _ in pts0) / len(pts0), sum(y for _, y in pts0) / len(pts0))
                if not trk or rel < 0 or not msg.get("c"):        # only while a pull is on and we're in combat
                    return
                # Whole party moved 30y+ within a moment = taken to another spot for a phase:
                # that spot gets worked out as its own arena change.
                # Compare each player with their own last spot (people coming into or leaving view
                # don't count), and only when most of the party jumped 30y+ at once.
                cur = {int(num(p[0])): (num(p[1]), num(p[2])) for p in (msg.get("p") or []) if isinstance(p, list) and len(p) >= 4}
                if self.prev_me and rel - self.prev_me[0] < 3000:
                    prev = self.prev_me[1]
                    both = [e for e in cur if e in prev]
                    moved = [e for e in both if math.hypot(cur[e][0] - prev[e][0], cur[e][1] - prev[e][1]) > 30]
                    if len(both) >= 2 and len(moved) >= max(2, int(len(both) * 0.75)):
                        self.seg = {"t0": rel, "from": max(0, int(rel / 1000) - 1), "bbox": None, "n": 0, "set": None}
                        print(f"  Party moved to another spot at {self.seg['from'] // 60}:{self.seg['from'] % 60:02d} - working out that arena")
                if cur:
                    self.prev_me = (rel, cur)
                    if self.seg:
                        self.seg["n"] += 1
                for x0, y0 in pts0:
                    self._extent(x0, y0)
                pts = [(num(p[1]), num(p[2])) for p in (msg.get("p") or []) if isinstance(p, list) and len(p) >= 4]
                if pts:
                    self.me = (sum(x for x, _ in pts) / len(pts), sum(y for _, y in pts) / len(pts))
                    self.ctr[0] += sum(x for x, _ in pts) / len(pts)
                    self.ctr[1] += sum(y for _, y in pts) / len(pts)
                    self.ctr[2] += 1
                for p in msg.get("p") or []:
                    if not isinstance(p, list) or len(p) < 4:
                        continue
                    eid, x, y, rot = int(num(p[0])), r2(num(p[1])), r2(num(p[2])), int(round(heading_to_rot(num(p[3]))))
                    last = trk["last"].get(eid)
                    # skip samples where nobody moved or turned (but keep one a second so gaps stay short)
                    if last and rel - last[0] < 1000 and abs(x - last[1]) < 0.05 and abs(y - last[2]) < 0.05 \
                            and abs((rot - last[3] + 180) % 360 - 180) < 3:
                        continue
                    trk["last"][eid] = (rel, x, y, rot)
                    trk["p"].setdefault(str(eid), []).append([rel, x, y, rot])
            elif k == "en":
                # enemies: bosses, adds, spawns with hitbox radius; recorded like the party
                cur = {}
                for e in msg.get("e") or []:
                    if isinstance(e, list) and len(e) >= 8:
                        cur[int(num(e[0]))] = (num(e[1]), num(e[2]), num(e[4]), bool(num(e[6])), str(e[7])[:60])
                self.enemies = cur
                if not trk or rel < 0 or not msg.get("c"):
                    return
                self._boss_phase(rel, cur)
                for e in msg.get("e") or []:
                    if isinstance(e, list) and len(e) >= 8 and num(e[4]) >= 4 and e[6]:   # boss-sized and targetable: include in arena extent (hidden helpers sit all over the room)
                        self._extent(num(e[1]), num(e[2]))
                for e in msg.get("e") or []:
                    if not isinstance(e, list) or len(e) < 8:
                        continue
                    eid = int(num(e[0]))
                    x, y, rot = r2(num(e[1])), r2(num(e[2])), int(round(heading_to_rot(num(e[3]))))
                    rad, hp, tg, nm = r2(num(e[4])), int(num(e[5])), 1 if num(e[6]) else 0, str(e[7])[:60]
                    meta = {"n": nm, "r": rad}
                    if trk["em_sent"].get(eid) != meta:
                        trk["em_sent"][eid] = meta
                        trk["em"][str(eid)] = meta
                    last = trk["elast"].get(eid)
                    if last and rel - last[0] < 1000 and abs(x - last[1]) < 0.05 and abs(y - last[2]) < 0.05 \
                            and abs((rot - last[3] + 180) % 360 - 180) < 3 and hp == last[4] and tg == last[5]:
                        continue
                    trk["elast"][eid] = (rel, x, y, rot, hp, tg)
                    trk["e"].setdefault(str(eid), []).append([rel, x, y, rot, hp, tg])
            if trk and time.time() - trk["t"] >= TRACK_FLUSH_S:
                self._flush_track()
                self._update_centre()

    # ---------- boss phases (ultimates) ----------
    def _boss_phase(self, rel, enemies):
        """Spots phase changes like Foresight does: the targetable enemies are replaced by a boss
        not seen yet this pull, or nothing was targetable for PHASE_GAP_S and something is again."""
        b = self.bph
        up = [(nm, rad) for (x, y, rad, tg, nm) in enemies.values() if tg and rad >= 2.5 and nm]
        names = {nm for nm, _ in up}
        if not names:
            if b["gap"] is None:
                b["gap"] = rel
            return
        swapped = bool(b["last"]) and not (names & b["last"]) and any(rad >= 4 and nm not in b["seen"] for nm, rad in up)
        long_gap = b["gap"] is not None and rel - b["gap"] >= PHASE_GAP_S * 1000
        last_start = b["starts"][-1] if b["starts"] else 0
        if (swapped or long_gap) and rel / 1000 - last_start > 10:
            self._phase_started(max(0, int(rel / 1000)), "new boss" if swapped else "back after a transition")
        b["gap"] = None
        b["last"] = names
        b["seen"] |= names

    def _phase_started(self, t, why):
        b = self.bph
        b["starts"].append(t)
        n = len(b["starts"]) + 1
        print(f"  Phase {n} at {t // 60}:{t % 60:02d} ({why})")
        if self.slide:
            self.q.put(("put", f"/slides/{self.slide}/bossPhases", list(b["starts"])))
        # a party move just before (taken to the phase's own platform) belongs to this phase
        if self.seg and not self.seg.get("phase") and t - self.seg["from"] <= 40:
            self.seg["phase"] = n
        # this phase's arena from an earlier pull's Overhead shot: switch to it now
        pa = ((self.fight or {}).get("phaseArenas") or {}).get(str(n))
        if isinstance(pa, dict):
            self._pull_phase(t, pa, n)
            print(f"  Arena for phase {n} applied")

    def _cur_boss_phase(self):
        return len(self.bph["starts"]) + 1

    def _pull_phase(self, t, pa, n, slide=None, phases=None):
        """Puts phase n's arena on one pull, from that pull's own phase start t."""
        own = phases is None
        lst = self.phases if own else phases
        out = [p for p in lst if isinstance(p, dict) and p.get("phase") != n and not (not p.get("phase") and abs(num(p.get("from")) - t) < 20)]
        out.append({"from": t, "phase": n, "arena": dict(pa)})
        out.sort(key=lambda p: num(p.get("from")))
        if own:
            self.phases = out
        sid = slide or self.slide
        if sid:
            self.q.put(("put", f"/slides/{sid}/arenaPhases", out))
        return out

    # ---------- waymarks (from Overhead) ----------
    WM_MARKS = ["A", "B", "C", "D", "1", "2", "3", "4"]

    def _put_waymarks(self, sid, marks):
        """Waymark items on one slide where they are in game; marks not placed are removed."""
        have = {m["m"]: m for m in marks}
        for i, mk in enumerate(self.WM_MARKS):
            iid = f"wm_{sid}_{mk}"
            m = have.get(mk)
            if not m:
                self.q.put(("item", iid, None))
                continue
            self.q.put(("item", iid, {"id": iid, "slide": sid, "type": "waymark", "mark": mk, "name": f"Waymark {mk}",
                                      "x": r2(num(m["x"])), "y": r2(num(m["y"])), "z": -100 + i, "size": 1, "color": "#ffffff",
                                      "opacity": 1, "stroke": True, "visible": True, "locked": False, "label": "", "labelSize": 1.5,
                                      "fromGame": True}))

    def _store_phase_arena(self, n, pa, keep_img=True):
        """Remembers phase n's arena on the fight, for the next pulls."""
        f = self.fight
        if not f:
            return
        pas = dict(f.get("phaseArenas") or {})
        old = pas.get(str(n))
        arena = dict(pa)
        if keep_img and isinstance(old, dict) and old.get("img") and not arena.get("img"):
            for k in ("img", "imgX", "imgY", "imgW", "imgRot", "shape", "w", "h"):
                if k in old:
                    arena[k] = old[k]
            if old.get("measured"):
                return  # measured by Overhead: keep it
        pas[str(n)] = arena
        f["phaseArenas"] = pas
        self.q.put(("put", f"/fights/{f['id']}/phaseArenas", pas))

    def _extent(self, x, y):
        if self.seg is not None:
            b = self.seg["bbox"]
            self.seg["bbox"] = [x, y, x, y] if b is None else [min(b[0], x), min(b[1], y), max(b[2], x), max(b[3], y)]
            return
        b = self.bbox
        self.bbox = [x, y, x, y] if b is None else [min(b[0], x), min(b[1], y), max(b[2], x), max(b[3], y)]

    def _centre_of(self, b, boss_x=None):
        """(cx, cy, radius) for everywhere people went (bounding box), see _update_centre."""
        cx, cy = (b[0] + b[2]) / 2, (b[1] + b[3]) / 2
        if boss_x is not None and abs(boss_x - cx) < 4:
            cx = boss_x
        for sx, sy in ((100, 100), (0, 0)):
            if math.hypot(cx - sx, cy - sy) < 8:
                cx, cy = sx, sy
                break
        else:
            cx, cy = round(cx * 2) / 2, round(cy * 2) / 2
        far = max(math.hypot(b[0] - cx, b[1] - cy), math.hypot(b[2] - cx, b[3] - cy),
                  math.hypot(b[0] - cx, b[3] - cy), math.hypot(b[2] - cx, b[1] - cy)) / math.sqrt(2)
        return cx, cy, max(15, math.ceil((far + 1) / 5) * 5)

    def _upsert_phase(self, frm, pa, keep_img=True):
        """Add/replace the arena change starting at `frm` (one within 20 s counts as the same) on
        this pull and on the fight, so later pulls switch at the same time."""
        def merged(lst):
            out, old = [], None
            for p in (lst or []):
                if isinstance(p, dict) and abs(num(p.get("from")) - frm) < 20:
                    old = p
                elif isinstance(p, dict):
                    out.append(p)
            arena = dict(pa)
            if keep_img and old and isinstance(old.get("arena"), dict) and old["arena"].get("img") and not arena.get("img"):
                for k in ("img", "imgX", "imgY", "imgW", "imgRot"):
                    if k in old["arena"]:
                        arena[k] = old["arena"][k]
            out.append({"from": num(old.get("from")) if old else frm, "arena": arena})
            return sorted(out, key=lambda p: num(p.get("from")))
        self.phases = merged(self.phases)
        if self.slide:
            self.q.put(("put", f"/slides/{self.slide}/arenaPhases", self.phases))
        f = self.fight
        if f:
            f["arenaPhases"] = merged(f.get("arenaPhases"))
            self.q.put(("put", f"/fights/{f['id']}/arenaPhases", f["arenaPhases"]))

    def _update_centre(self):
        """Arena centre and size, once ~10 s of the pull is in.
        Centre: the middle of everywhere the party (and the boss) has been, which works for arenas
        at any coordinate; the boss's starting X is used when close (bosses start on the centre
        line, usually towards the far side); (100,100) / (0,0) when within 8y of them.
        Radius: furthest anyone got from the centre, rounded up to 5y (never smaller than 15)."""
        if self.seg and self.slide and self.arena and self.seg["n"] >= 50 and self.seg["bbox"]:
            cx, cy, rad = self._centre_of(self.seg["bbox"])
            if self.seg["set"] != (cx, cy, rad):
                self.seg["set"] = (cx, cy, rad)
                pa = {k: v for k, v in self.arena.items() if not k.startswith("img")}
                pa.update(cx=cx, cy=cy, radius=rad)
                n = self.seg.get("phase")
                stored = ((self.fight or {}).get("phaseArenas") or {}).get(str(n)) if n else None
                if isinstance(stored, dict) and stored.get("measured"):
                    return  # Overhead measured this phase's arena already
                if n:
                    self._pull_phase(self.bph["starts"][n - 2], pa, n)
                    self._store_phase_arena(n, pa)
                else:
                    self._upsert_phase(self.seg["from"], pa)
                print(f"  Arena change at {self.seg['from'] // 60}:{self.seg['from'] % 60:02d}: centre ({cx:g}, {cy:g}), radius {rad:g}")
            return
        if not self.slide or not self.arena or self.ctr[2] < 50 or not self.bbox:
            return
        if (self.fight or {}).get("measured"):
            return  # measured in game by Overhead: that beats the movement estimate
        if any(num(p.get("from")) > 0 for p in self.phases if isinstance(p, dict)) and \
                time.time() * 1000 - self.slide_t0 > 1000 * min(num(p.get("from")) for p in self.phases if isinstance(p, dict) and num(p.get("from")) > 0):
            return  # past an arena change: movement now belongs to a different arena
        cx, cy, radius = self._centre_of(self.bbox, self.boss[1] if self.boss else None)
        cur = (num(self.arena.get("cx"), 100), num(self.arena.get("cy"), 100), num(self.arena.get("radius"), 20))
        new = (cx, cy, max(radius, cur[2]) if self.ctr_set else radius)
        if self.ctr_set == new or (math.hypot(cx - cur[0], cy - cur[1]) < 1 and abs(new[2] - cur[2]) < 1):
            self.ctr_set = new
            return
        self.ctr_set = new
        self.arena = dict(self.arena, cx=new[0], cy=new[1], radius=new[2])
        self.q.put(("put", f"/slides/{self.slide}/arena", self.arena))
        f = self.fight
        if f and (f.get("auto") or not f.get("arena")):          # remember it for the next pulls of this fight
            f["arena"] = dict(f.get("arena") or self.arena, cx=new[0], cy=new[1], radius=new[2])
            self.q.put(("put", f"/fights/{f['id']}/arena", f["arena"]))
        self.last_arena = (self.fight, self.slide, self.arena)
        print(f"  Arena: centre ({new[0]:g}, {new[1]:g}), radius {new[2]:g}")

    # ---------- Overhead plugin ----------
    def arena_info(self):
        """What Overhead should photograph: the current (or last) pull's arena."""
        with self.lock:
            fight, slide, arena = (self.fight, self.slide, self.arena) if self.slide and self.arena else (self.last_arena or (None, None, None))
            if not arena:
                return None
            if self.seg and self.seg.get("set") and self.slide == slide:
                cx, cy, rad = self.seg["set"]
                return {"cx": cx, "cy": cy, "radius": rad, "phase": self.seg["from"],
                        "fight": (fight or {}).get("id", ""), "name": (fight or {}).get("name", ""), "slide": slide or ""}
            return {"cx": num(arena.get("cx"), 100), "cy": num(arena.get("cy"), 100), "radius": num(arena.get("radius"), 20),
                    "fight": (fight or {}).get("id", ""), "name": (fight or {}).get("name", ""), "slide": slide or ""}

    def arena_image(self, body):
        """Overhead sent a top-down picture: store it and make it the fight's arena picture,
        lined up by the centre and width it was taken with (so no manual aligning)."""
        d = json.loads(body)
        data = str(d.get("data", ""))
        if not data.startswith("data:image/"):
            return "no image"
        with self.lock:
            fight, slide, arena = (self.fight, self.slide, self.arena) if self.slide and self.arena else (self.last_arena or (None, None, None))
        iid = "ovh" + str(int(time.time() * 1000))
        name = str(d.get("name", "Overhead"))[:80]
        # The picture itself is big (1-3 MB): write it straight away, outside the queue, and say how it went.
        kb = len(data) // 1024
        ok = self.args.dry_run or self._request("PUT", self.base + f"/meta/img_{iid}",
                                                {"id": "img_" + iid, "data": data, "w": int(num(d.get("w"))), "h": int(num(d.get("h"))), "name": name},
                                                attr="iconn") is not None
        if not ok:
            print(f"  ! Couldn't save the Overhead picture to the board ({kb} KB)")
            return f"couldn't save the picture to the board ({kb} KB) - see the relay window"
        print(f"  Overhead picture saved to the board ({kb} KB)")
        wms = [m for m in (d.get("waymarks") or []) if isinstance(m, dict) and str(m.get("m")) in self.WM_MARKS]
        if wms and fight:
            wms = [{"m": str(m["m"]), "x": r2(num(m.get("x"))), "y": r2(num(m.get("y")))} for m in wms]
            fight["waymarks"] = wms
            self.q.put(("put", f"/fights/{fight['id']}/waymarks", wms))
            wslides = [slide] if slide else []
            if not self.args.dry_run:
                allsl = self._request("GET", self.base + "/slides", attr="iconn") or {}
                wslides += [sid for sid, sl in allsl.items() if sid != slide and isinstance(sl, dict) and sl.get("kind") == "pull"
                            and (sl.get("fight") or "") == fight["id"]]
            for sid in wslides:
                self._put_waymarks(sid, wms)
            print(f"  Waymarks {' '.join(m['m'] for m in wms)} put on {len(wslides)} pull(s) of {fight.get('name', '')}")
        upd = {"img": iid, "imgX": num(d.get("cx")), "imgY": num(d.get("cy")), "imgW": round(2 * num(d.get("half")), 2), "imgRot": 0}
        # Shape and size measured in game from the arena's walls / floor edge
        a = d.get("arena")
        if isinstance(a, dict) and a.get("shape") in ("circle", "square", "rect"):
            upd.update(shape=a["shape"], cx=num(a.get("cx")), cy=num(a.get("cy")), radius=num(a.get("radius"), 20))
            if a["shape"] == "rect":
                upd.update(w=num(a.get("w"), 40), h=num(a.get("h"), 30))
            print(f"  Arena measured in game: {a['shape']} " +
                  (f"{num(a.get('w')):g}x{num(a.get('h')):g}" if a["shape"] == "rect" else f"radius/half-width {num(a.get('radius')):g}") +
                  f", centre ({num(a.get('cx')):g}, {num(a.get('cy')):g})")
        n = self._cur_boss_phase() if self.slide == slide else 1
        if n >= 2 and slide and arena:
            # Ultimates: phase 2+ gets its own arena, switched to whenever that phase starts
            # (not at a fixed time - phases end early on a faster kill), on this pull, the next
            # ones, and every earlier pull that got that far.
            t = self.bph["starts"][n - 2]
            with self.lock:
                base = next((p["arena"] for p in self.phases if isinstance(p, dict) and p.get("phase") == n), arena)
                pa = {k: v for k, v in dict(base, **upd).items()}
                if num(d.get("radius")) > 0:
                    pa["radius"] = num(d.get("radius"))
                if isinstance(a, dict) and a.get("shape"):
                    pa["measured"] = True
                self._pull_phase(t, pa, n)
                self._store_phase_arena(n, pa, keep_img=False)
            m = 0
            if fight and not self.args.dry_run:
                slides = self._request("GET", self.base + "/slides", attr="iconn") or {}
                for sid, sl in slides.items():
                    if sid == slide or not isinstance(sl, dict) or sl.get("kind") != "pull" or (sl.get("fight") or "") != fight["id"]:
                        continue
                    starts = sl.get("bossPhases") or []
                    if len(starts) >= n - 1:
                        self._pull_phase(int(num(starts[n - 2])), pa, n, slide=sid, phases=list(sl.get("arenaPhases") or []))
                        m += 1
            where = f"phase {n} of {(fight or {}).get('name', 'this pull')}" + (f" (and {m} earlier pulls)" if m else "")
            print(f"  Arena picture for {where}")
            return f"ok|{where}"
        if (d.get("phase") or self.seg) and slide and arena and self.slide == slide:
            # The arena changed mid-fight (ultimates), or the party was moved to another spot: the
            # picture goes on that arena change (from when the party moved, or a moment before now),
            # on this pull and on the fight so later pulls get it too.
            with self.lock:
                if self.seg:
                    t = self.seg["from"]
                    base = next((p["arena"] for p in self.phases if isinstance(p, dict) and abs(num(p.get("from")) - t) < 20), arena)
                else:
                    t = max(0, int((time.time() * 1000 - self.slide_t0) / 1000) - 2)
                    base = arena
                pa = dict(base, **upd)
                if num(d.get("radius")) > 0:
                    pa["radius"] = num(d.get("radius"))
                self._upsert_phase(t, pa, keep_img=False)
            print(f"  Arena change from {t // 60}:{t % 60:02d} has its picture now ({(fight or {}).get('name', 'this pull')})")
            return f"ok|the arena change from {t // 60}:{t % 60:02d} of {(fight or {}).get('name', 'this pull')}"
        if fight:
            fa = dict(fight.get("arena") or arena or DEFAULT_ARENA, **upd)
            fight["arena"] = fa
            if isinstance(a, dict) and a.get("shape"):
                fight["measured"] = True
                self.q.put(("put", f"/fights/{fight['id']}/measured", True))
            self.q.put(("put", f"/fights/{fight['id']}/arena", fa))
        if slide and arena:
            na = dict(arena, **upd)
            with self.lock:
                if self.slide == slide:
                    self.arena = na
            self.q.put(("put", f"/slides/{slide}/arena", na))
        # every earlier pull of this fight gets it too
        n = 0
        if fight and not self.args.dry_run:
            slides = self._request("GET", self.base + "/slides", attr="iconn") or {}
            for sid, sl in slides.items():
                if sid == slide or not isinstance(sl, dict) or sl.get("kind") != "pull" or (sl.get("fight") or "") != fight["id"]:
                    continue
                self.q.put(("put", f"/slides/{sid}/arena", dict(sl.get("arena") or arena or DEFAULT_ARENA, **upd)))
                n += 1
        where = f"{(fight or {}).get('name', 'the current pull')}" + (f" and {n} earlier pulls" if n else "")
        print(f"  Arena picture from Overhead added to {where}")
        return f"ok|the starting arena of {where}"

    def _flush_track(self):
        trk = self.trk
        if not trk or (not trk["p"] and not trk["s"] and not trk.get("e") and not trk.get("em")):
            if trk:
                trk["t"] = time.time()
            return
        chunk = {"p": trk["p"], "s": trk["s"]}
        if trk.get("e"):
            chunk["e"] = trk["e"]
        if trk.get("em"):
            chunk["em"] = trk["em"]
        self.q.put(("put", f"/tracks/{trk['sid']}/c/{trk['n']:05d}", chunk))
        trk["n"] += 1
        trk["p"], trk["s"], trk["e"], trk["em"], trk["t"] = {}, [], {}, {}, time.time()

    def _track_timer(self):
        while True:
            time.sleep(0.25)
            with self.lock:
                if self.trk and time.time() - self.trk["t"] >= TRACK_FLUSH_S:
                    self._flush_track()

    def handle(self, line):
        line = line.strip().strip("\x00")
        if line.startswith("{"):                          # Footprints plugin
            try:
                self.track(json.loads(line))
            except Exception as e:
                print(f"  ! Could not read Footprints data ({e})")
            return
        if "] " in line and "|" in line.split("] ", 1)[1]:   # tolerate log-style prefixes "12:41:21.528 | DBG | [Logger] ..."
            line = line.split("] ", 1)[1]
        if not line:
            return
        f = line.split("|")
        if len(f) < 3:
            return
        typ = f[2].strip().lower()
        if typ == "combat_start":
            self.start_pull(int(num(f[1], time.time() * 1000)))
        elif typ in ("combat_end", "combat_stop", "wipe"):
            print(f"=== {typ} ===")
        elif len(f) >= 17:
            try:
                self.attack(f, line)
            except Exception as e:
                print(f"  ! Could not read line ({e}): {line[:120]}")


def main():
    ap = argparse.ArgumentParser(description="Relay FFXIV combat lines to the shared mechanics board.")
    ap.add_argument("--port", type=int, default=49002)
    ap.add_argument("--host", default="127.0.0.1", help="interface to listen on (default: this PC only)")
    ap.add_argument("--board", default="raid", help="board name (matches #b=name in the website URL)")
    ap.add_argument("--types", default="cast,effect", help="which line types become shapes (default cast,effect)")
    ap.add_argument("--cone", type=float, default=90, help="cone angle in degrees (not in the data; default 90)")
    ap.add_argument("--donut", type=float, default=0.4, help="donut inner radius as a fraction of outer (default 0.4)")
    ap.add_argument("--cx", type=float, default=100); ap.add_argument("--cy", type=float, default=100)
    ap.add_argument("--radius", type=float, default=20, help="arena radius for new pull slides")
    ap.add_argument("--no-auto-fight", action="store_true",
                    help="file pulls under the fight picked on the website instead of one per duty")
    ap.add_argument("--dry-run", action="store_true", help="print instead of posting to the board")
    args = ap.parse_args()
    args.types = {t.strip().lower() for t in args.types.split(",") if t.strip()}

    board = Board(args)

    class UDP(socketserver.BaseRequestHandler):
        def handle(self):
            for ln in self.request[0].decode("utf-8", "replace").splitlines():
                board.handle(ln)

    class TCP(socketserver.StreamRequestHandler):
        def handle(self):
            first = self.rfile.readline().decode("utf-8", "replace")
            if first.split(" ")[0] in ("POST", "PUT", "OPTIONS", "GET"):   # HTTP
                length = 0
                while True:
                    h = self.rfile.readline().decode("latin-1").strip()
                    if not h:
                        break
                    if h.lower().startswith("content-length:"):
                        length = int(h.split(":", 1)[1].strip() or 0)
                body = self.rfile.read(length).decode("utf-8", "replace") if length else ""
                path = first.split(" ")[1] if len(first.split(" ")) > 1 else "/"
                out, ctype = "ok", "text/plain"
                try:
                    if path.startswith("/arena-image"):
                        out = board.arena_image(body)
                    elif path.startswith("/arena"):
                        info = board.arena_info()
                        out, ctype = json.dumps(info or {}), "application/json"
                    else:
                        for ln in body.splitlines():
                            board.handle(ln)
                except Exception as e:
                    out = "error: " + str(e)
                data = out.encode("utf-8")
                self.wfile.write(b"HTTP/1.1 200 OK\r\nAccess-Control-Allow-Origin: *\r\n"
                                 b"Access-Control-Allow-Headers: *\r\nAccess-Control-Allow-Methods: GET, POST, OPTIONS\r\n"
                                 + f"Content-Type: {ctype}\r\nContent-Length: {len(data)}\r\nConnection: close\r\n\r\n".encode() + data)
                return
            board.handle(first)
            for raw in self.rfile:
                board.handle(raw.decode("utf-8", "replace"))

    socketserver.ThreadingUDPServer.allow_reuse_address = True
    socketserver.ThreadingTCPServer.allow_reuse_address = True
    socketserver.ThreadingTCPServer.daemon_threads = True
    try:
        udp = socketserver.ThreadingUDPServer((args.host, args.port), UDP)
        tcp = socketserver.ThreadingTCPServer((args.host, args.port), TCP)
    except OSError as e:
        print(f"Port {args.port} is busy ({e}). Close the other program using it, or run with --port.")
        sys.exit(1)
    for srv in (udp, tcp):
        threading.Thread(target=srv.serve_forever, daemon=True).start()

    print(f"FFXIV board relay listening on {args.host}:{args.port} (UDP, TCP and HTTP)")
    print(f"Board: '{args.board}'  ->  https://lestoli.github.io/ffxiv-board/" + ("" if args.board == "raid" else f"#b={args.board}"))
    print(f"Shapes from: {', '.join(sorted(args.types))}.")
    print(f"Recording fight: {board.fight_name or '(none - pulls go to Unsorted; use + New fight on the website)'}  (last pull #{board.pull_n})")
    print("Waiting for combat_start... (Ctrl+C to stop)\n")
    try:
        while True:
            time.sleep(1)
    except KeyboardInterrupt:
        print("\nStopping relay. Pull slides stay on the board.")


if __name__ == "__main__":
    main()
