#!/usr/bin/env python3
"""
Scattergories party server (no dependencies, Python 3.7+).

Run:   python3 server.py            (default port 8000)
       python3 server.py 9000       (custom port)

Host screen (on the computer running this):  http://localhost:8000/host
Players (phones on the same wifi):           the http://192.168.x.x:8000 address printed at startup
"""
import hashlib
import hmac
import json
import os
import random
import re
import socket
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from http.cookies import SimpleCookie
from urllib.parse import parse_qs, unquote, urlparse

PORT = next((int(a) for a in sys.argv[1:] if a.isdigit()), int(os.environ.get("PORT", "8000") or 8000))
# Cloud mode: set HOST_PASSWORD and the host screen works from anywhere after a password login
# (instead of only from the computer running the server).
HOST_PASSWORD = os.environ.get("HOST_PASSWORD", "")
HOST_TOKEN = hashlib.sha256(("scattergories|" + HOST_PASSWORD).encode()).hexdigest() if HOST_PASSWORD else ""
ANY_HOST = "--any-host" in sys.argv  # let any device open /host (default: only this computer)

TEAMS = [
    ("Table 1", "#e5484d"), ("Table 2", "#3e63dd"), ("Table 3", "#30a46c"), ("Table 4", "#f5b800"),
    ("Table 5", "#8e4ec6"), ("Table 6", "#f76b15"), ("Table 7", "#12a594"), ("Table 8", "#d6409f"),
    ("Table 9", "#8b5e3c"), ("Table 10", "#1f2a6b"), ("Table 11", "#7fb800"), ("Table 12", "#8e1b2b"),
    ("Table 13", "#2da8e0"), ("Table 14", "#ff7a6b"), ("Table 15", "#5b6b7c"), ("Table 16", "#a493e8"),
    ("Table 17", "#8a8a8a"), ("Table 18", "#7a7a1f"), ("Table 19", "#ffab76"), ("Table 20", "#222222"),
]  # up to 20 tables
TEAM_SIZE = 5
GRACE = 8  # seconds after the timer ends during which phones may still send their final answers
LETTERS = list("ABCDEFGHIJKLMNOPRSTW")

CATEGORY_PACKS = {
    "christmas": {"label": "Christmas", "emoji": "🎄", "cats": [
        "Christmas songs or carols", "Things on a Christmas tree", "Things in Santa's sack",
        "Christmas movies or specials", "Foods at a Christmas dinner", "Christmas cookies or desserts",
        "Holiday drinks", "Things you wrap", "Things in a stocking", "Winter clothing",
        "Things you find in the snow", "Christmas decorations", "Things that jingle",
        "Things that sparkle or glow", "Gifts you'd love to get", "Gifts nobody wants",
        "Things at the North Pole", "Santa's helpers or reindeer", "Things you do on Christmas Eve",
        "Winter activities", "Things that are red", "Things that are green", "Things that are white",
        "Things that melt", "Things on a gingerbread house", "Things you hang on a wall or door",
        "Things on a Christmas card", "Holiday traditions", "Places to travel for the holidays",
        "Things you find under the tree", "Cold weather words", "Things a Christmas elf would do",
    ]},
    "church": {"label": "Church", "emoji": "⛪", "cats": [
        "Books of the Bible", "Men of the Bible", "Women of the Bible", "Bible stories",
        "Animals in the Bible", "Places in the Bible", "Things in a church building",
        "Things in a Sunday school room", "Hymns or worship songs", "Things you do at church",
        "Things at a church potluck", "Church events or ministries", "Instruments in worship",
        "Things in a nativity scene", "Names or titles for Jesus", "Things you pray for",
        "Things you give thanks for", "Things a pastor does", "Things in a choir or sanctuary",
        "Things at Easter", "Things at a baptism or wedding", "Things that are holy or sacred",
        "Virtues or good qualities", "Things you'd hear in a sermon", "Church volunteer jobs",
        "Words in Christmas hymns", "Things in the Christmas story", "Things you bring to Sunday school",
        "Things on a church bulletin board", "Things you do on Sunday morning",
    ]},
    "snoopy": {"label": "Snoopy & Peanuts", "emoji": "🐶", "cats": [
        "Peanuts characters", "Things Snoopy might pretend to be", "Things on or around a doghouse",
        "Dog breeds", "Famous cartoon dogs", "Dog names", "Things a beagle would love to eat",
        "Things that make Charlie Brown say good grief", "Things you'd put on a sad little Christmas tree",
        "Things Linus would hold for comfort", "Things Lucy would charge a nickel for",
        "Things at a baseball game", "Things you kick", "Things that get stuck in a tree",
        "Things that fly", "Birds", "Things you'd write on a typewriter", "Things at a pumpkin patch",
        "Things on a skating pond", "Things in a school lunchbox", "Things on a football field",
        "Comic strips or cartoons", "Things in an airplane or airport", "Things a dog does when it's happy",
        "Things on a winter walk with a dog", "Foods in a supper dish", "Things that go wrong",
        "Things you'd do on a dog's day off",
    ]},
}

# Optional artwork: drop your own image files (png/jpg/gif/webp/svg) into the "art" folder next to this
# script and they appear on the host lobby and on players' phones.
ART_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "art")
ART_EXT = {".png": "image/png", ".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".gif": "image/gif",
           ".webp": "image/webp", ".svg": "image/svg+xml"}


def art_urls():
    try:
        names = sorted(n for n in os.listdir(ART_DIR) if os.path.splitext(n)[1].lower() in ART_EXT)
    except OSError:
        return []
    return ["/art/" + n for n in names[:6]]


lock = threading.RLock()


def new_state():
    return {
        "phase": "lobby",  # lobby | playing | over | review
        "round": 0, "letter": None, "categories": [], "ends_at": 0,
        "settings": {"teams": 4, "cats": 12, "minutes": 5, "packs": ["christmas", "church", "snoopy"]},
        "players": {},   # pid -> {name, team}
        "answers": {},   # pid -> [str]
        "flips": set(),  # "pid|catidx" the host toggled from the automatic verdict
        "review_idx": 0,
        "totals": {},    # team idx -> banked points from finished rounds
        "used_letters": [], "used_cats": [],
    }


S = new_state()


def tick():
    if S["phase"] == "playing" and time.time() >= S["ends_at"]:
        S["phase"] = "over"


def norm(s):
    s = re.sub(r"[^a-z0-9 ]", "", s.lower()).strip()
    s = re.sub(r"^(the|a|an) ", "", s)
    s = re.sub(r"\s+", " ", s)
    if len(s) > 3 and s.endswith("s"):
        s = s[:-1]
    return s


def starts_ok(text, letter):
    t = re.sub(r"^[^A-Za-z0-9]+", "", text)
    return bool(t) and t[0].upper() == letter


def compute_review():
    letter = S["letter"]
    ncat = len(S["categories"])
    nteams = S["settings"]["teams"]
    scores = [0] * nteams
    pids = sorted(
        (pid for pid, p in S["players"].items() if p["team"] is not None and p["team"] < nteams),
        key=lambda pid: (S["players"][pid]["team"], S["players"][pid]["name"].lower()),
    )
    cats = []
    for i in range(ncat):
        entries = []
        for pid in pids:
            ans = S["answers"].get(pid, [])
            text = (ans[i] if i < len(ans) else "").strip()
            if not text:
                continue
            p = S["players"][pid]
            entries.append({"pid": pid, "name": p["name"], "team": p["team"], "text": text,
                            "key": norm(text), "letter_ok": starts_ok(text, letter)})
        teams_by_key = {}
        for e in entries:
            if e["letter_ok"]:
                teams_by_key.setdefault(e["key"], set()).add(e["team"])
        counted_keys = set()
        out = []
        for e in entries:
            note = ""
            if not e["letter_ok"]:
                auto, note = False, "wrong letter"
            elif len(teams_by_key[e["key"]]) > 1:
                auto, note = False, "same as another table"
            else:
                auto = True
            flipped = "%s|%d" % (e["pid"], i) in S["flips"]
            ok = auto != flipped
            ck = (e["team"], e["key"])
            if ok and ck in counted_keys:
                ok, note = False, "same table had it too"
            elif ok:
                counted_keys.add(ck)
            if flipped:
                note = "accepted by host" if ok else "rejected by host"
            if ok:
                scores[e["team"]] += 1
            out.append({"pid": e["pid"], "name": e["name"], "team": e["team"],
                        "text": e["text"], "counted": ok, "note": note})
        cats.append(out)
    return {"cats": cats, "scores": scores}


def public_state(pid):
    tick()
    n = S["settings"]["teams"]
    counts = [0] * n
    for p in S["players"].values():
        if p["team"] is not None and p["team"] < n:
            counts[p["team"]] += 1
    d = {
        "now": time.time(), "phase": S["phase"], "round": S["round"], "cap": TEAM_SIZE,
        "teams": [{"idx": i, "name": TEAMS[i][0], "color": TEAMS[i][1], "count": counts[i]} for i in range(n)],
        "totals": [S["totals"].get(i, 0) for i in range(n)],
        "letter": None, "categories": [], "ends_at": 0, "art": art_urls(),
    }
    if S["phase"] != "lobby":
        d["letter"], d["categories"], d["ends_at"] = S["letter"], S["categories"], S["ends_at"]
    me = S["players"].get(pid)
    d["me"] = None if not me else {"name": me["name"], "team": me["team"], "answers": S["answers"].get(pid, [])}
    return d


def host_state(base_url=""):
    d = public_state(None)
    d["url"] = base_url or PUBLIC_URL or "http://%s:%d" % (LAN_IP, PORT)
    d["other_urls"] = [] if (PUBLIC_URL or base_url) else ["http://%s:%d" % (ip, PORT) for ip in LAN_IPS[1:]]
    d["settings"] = S["settings"]
    d["packs"] = [{"id": k, "label": v["label"], "emoji": v["emoji"], "count": len(v["cats"])}
                  for k, v in CATEGORY_PACKS.items()]
    d["review_idx"] = S["review_idx"]
    d["players"] = [
        {"pid": pid, "name": p["name"], "team": p["team"],
         "filled": sum(1 for a in S["answers"].get(pid, []) if a.strip())}
        for pid, p in S["players"].items()
    ]
    if S["phase"] == "review":
        d["review"] = compute_review()
    return d


def pick_unused(pool, used, k):
    avail = [x for x in pool if x not in used]
    if len(avail) < k:
        del used[:]
        avail = list(pool)
    chosen = random.sample(avail, k)
    used.extend(chosen)
    return chosen


def start_round():
    s = S["settings"]
    S["round"] += 1
    S["letter"] = pick_unused(LETTERS, S["used_letters"], 1)[0]
    if len(S["used_letters"]) >= len(LETTERS) - 2:
        S["used_letters"] = [S["letter"]]
    pool = [c for k in s["packs"] for c in CATEGORY_PACKS[k]["cats"]]
    S["categories"] = pick_unused(pool, S["used_cats"], min(s["cats"], len(pool)))
    S["answers"] = {}
    S["flips"] = set()
    S["review_idx"] = 0
    S["ends_at"] = time.time() + s["minutes"] * 60
    S["phase"] = "playing"


def clamp(v, lo, hi, default):
    try:
        return max(lo, min(hi, float(v)))
    except (TypeError, ValueError):
        return default


def handle_post(path, body, is_host):
    with lock:
        tick()
        if path == "/api/join":
            pid = str(body.get("pid", ""))[:64]
            name = str(body.get("name", "")).strip()[:20]
            team = body.get("team")
            if not pid or not name:
                return {"error": "Enter your name"}
            if team is not None:
                if not isinstance(team, int) or not (0 <= team < S["settings"]["teams"]):
                    return {"error": "Unknown table"}
                cur = S["players"].get(pid)
                if cur and cur["team"] is not None and S["phase"] == "playing":
                    return {"error": "Tables are locked during a round"}
                members = sum(1 for k, p in S["players"].items() if p["team"] == team and k != pid)
                if members >= TEAM_SIZE:
                    return {"error": "That table is full"}
            S["players"][pid] = {"name": name, "team": team}
            return {"ok": True}

        if path == "/api/answers":
            pid = str(body.get("pid", ""))
            if pid not in S["players"] or body.get("round") != S["round"]:
                return {"error": "stale"}
            if S["phase"] == "playing" or (S["phase"] in ("over", "review") and time.time() <= S["ends_at"] + GRACE):
                ans = body.get("answers") or []
                n = len(S["categories"])
                S["answers"][pid] = [str(a)[:60] for a in ans[:n]]
                return {"ok": True}
            return {"error": "closed"}

        if not is_host:
            return {"error": "host only"}

        if path == "/api/host/config":
            if S["phase"] == "playing":
                return {"error": "round in progress"}
            st = S["settings"]
            st["teams"] = int(clamp(body.get("teams"), 2, len(TEAMS), st["teams"]))
            st["cats"] = int(clamp(body.get("cats"), 5, 25, st["cats"]))
            st["minutes"] = clamp(body.get("minutes"), 0.5, 30, st["minutes"])
            if isinstance(body.get("packs"), list):
                chosen = [k for k in CATEGORY_PACKS if k in body["packs"]]
                if chosen:
                    st["packs"] = chosen
            for p in S["players"].values():
                if p["team"] is not None and p["team"] >= st["teams"]:
                    p["team"] = None
            return {"ok": True}
        if path == "/api/host/start":
            if S["phase"] in ("lobby", "over", "review"):
                start_round()
            return {"ok": True}
        if path == "/api/host/end":
            if S["phase"] == "playing":
                S["ends_at"] = time.time()
                S["phase"] = "over"
            return {"ok": True}
        if path == "/api/host/review":
            if S["phase"] == "over":
                S["phase"] = "review"
                S["review_idx"] = 0
            return {"ok": True}
        if path == "/api/host/idx":
            n = len(S["categories"])
            S["review_idx"] = int(clamp(body.get("idx"), 0, max(0, n - 1), 0))
            return {"ok": True}
        if path == "/api/host/flip":
            key = "%s|%d" % (body.get("pid"), int(body.get("idx", 0)))
            S["flips"].symmetric_difference_update({key})
            return {"ok": True}
        if path == "/api/host/next":
            if S["phase"] in ("over", "review"):
                r = compute_review()
                for i, pts in enumerate(r["scores"]):
                    S["totals"][i] = S["totals"].get(i, 0) + pts
                S["phase"] = "lobby"
            return {"ok": True}
        if path == "/api/host/kick":
            S["players"].pop(str(body.get("pid")), None)
            S["answers"].pop(str(body.get("pid")), None)
            return {"ok": True}
        if path == "/api/host/reset":
            settings = S["settings"]
            S.clear()
            S.update(new_state())
            S["settings"] = settings
            return {"ok": True}
    return {"error": "not found"}


def lan_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("10.255.255.255", 1))
        return s.getsockname()[0]
    except Exception:
        return "127.0.0.1"
    finally:
        s.close()


def all_ips():
    ips = []
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            ips.append(info[4][0])
    except Exception:
        pass
    ips.insert(0, lan_ip())
    seen, out = set(), []
    for ip in ips:
        if ip not in seen and not ip.startswith(("127.", "169.254.")):
            seen.add(ip)
            out.append(ip)
    return out or ["127.0.0.1"]


LAN_IPS = all_ips()
LAN_IP = LAN_IPS[0]
LOCAL_ADDRS = {"127.0.0.1", "::1", "::ffff:127.0.0.1"} | set(LAN_IPS)
# --url=https://something.trycloudflare.com  -> show this address to players instead of the wifi address
PUBLIC_URL = next((a.split("=", 1)[1].rstrip("/") for a in sys.argv[1:] if a.startswith("--url=")),
                  os.environ.get("PUBLIC_URL", "").rstrip("/"))
FORWARD_HEADERS = ("X-Forwarded-For", "Forwarded", "Cf-Connecting-Ip", "X-Real-Ip", "Via")


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *a):
        pass

    def has_host_cookie(self):
        if not HOST_TOKEN:
            return False
        try:
            c = SimpleCookie(self.headers.get("Cookie", ""))
            return "sg_host" in c and hmac.compare_digest(c["sg_host"].value, HOST_TOKEN)
        except Exception:
            return False

    def base_url(self):
        proto = (self.headers.get("X-Forwarded-Proto") or "http").split(",")[0].strip()
        host = self.headers.get("Host", "")
        return "%s://%s" % (proto, host) if host else ""

    def is_host(self):
        if HOST_PASSWORD:  # cloud mode: only a valid password login counts
            return self.has_host_cookie()
        # Requests relayed by a tunnel arrive from 127.0.0.1 but carry forwarding headers: never treat as host.
        if any(self.headers.get(h) for h in FORWARD_HEADERS):
            return False
        return ANY_HOST or self.client_address[0] in LOCAL_ADDRS

    def send(self, code, body, ctype="application/json; charset=utf-8"):
        data = body if isinstance(body, bytes) else body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        u = urlparse(self.path)
        if u.path in ("/", "/play"):
            return self.send(200, PLAY_HTML, "text/html; charset=utf-8")
        if u.path == "/host":
            if HOST_PASSWORD and not self.is_host():
                return self.send(200, LOGIN_HTML, "text/html; charset=utf-8")
            if not self.is_host():
                return self.send(403, "The host screen can only be opened on the computer running the server.",
                                 "text/plain; charset=utf-8")
            return self.send(200, HOST_HTML, "text/html; charset=utf-8")
        if u.path.startswith("/art/"):
            name = os.path.basename(unquote(u.path[5:]))
            fp = os.path.join(ART_DIR, name)
            ext = os.path.splitext(name)[1].lower()
            if ext in ART_EXT and os.path.isfile(fp):
                with open(fp, "rb") as f:
                    return self.send(200, f.read(), ART_EXT[ext])
            return self.send(404, "Not found", "text/plain")
        if u.path == "/api/state":
            pid = parse_qs(u.query).get("pid", [""])[0]
            with lock:
                return self.send(200, json.dumps(public_state(pid)))
        if u.path == "/api/host/state":
            if not self.is_host():
                return self.send(403, json.dumps({"error": "host only"}))
            with lock:
                return self.send(200, json.dumps(host_state(self.base_url() if HOST_PASSWORD else "")))
        self.send(404, "Not found", "text/plain")

    def do_POST(self):
        n = int(self.headers.get("Content-Length") or 0)
        try:
            body = json.loads(self.rfile.read(n) or b"{}")
        except ValueError:
            body = {}
        path = urlparse(self.path).path
        if path == "/api/host/login":
            ok = bool(HOST_PASSWORD) and hmac.compare_digest(str(body.get("password", "")), HOST_PASSWORD)
            if not ok:
                time.sleep(1)  # slow down guessing
                return self.send(200, json.dumps({"error": "Wrong password"}))
            secure = "; Secure" if self.headers.get("X-Forwarded-Proto", "").startswith("https") else ""
            data = json.dumps({"ok": True}).encode()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Set-Cookie", "sg_host=%s; Path=/; HttpOnly; SameSite=Lax; Max-Age=86400%s" % (HOST_TOKEN, secure))
            self.end_headers()
            self.wfile.write(data)
            return
        self.send(200, json.dumps(handle_post(path, body, self.is_host())))


LOGIN_HTML = r'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Scattergories - Host login</title>
<style>body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;background:#f6ead0;font-family:"Chalkboard SE","Comic Sans MS",system-ui,sans-serif;color:#1a1a1a}
.box{background:#fffdf7;border:4px solid #1a1a1a;border-radius:20px;box-shadow:6px 6px 0 #1a1a1a;padding:28px;width:min(92vw,380px)}
h1{margin:0 0 14px;font-size:26px}input{width:100%;font:inherit;font-size:18px;padding:12px;border:3px solid #1a1a1a;border-radius:12px;background:#fff}
button{margin-top:14px;width:100%;font:inherit;font-weight:800;font-size:20px;padding:12px;border:3px solid #1a1a1a;border-radius:14px;background:#f7c600;box-shadow:3px 3px 0 #1a1a1a}
#e{color:#c1121f;font-weight:700;min-height:22px;margin-top:8px}</style></head><body>
<form class="box" id="f"><h1>Host login</h1><input id="p" type="password" placeholder="Host password" autofocus>
<button>Log in</button><div id="e"></div></form>
<script>document.getElementById('f').onsubmit=async e=>{e.preventDefault();
const r=await fetch('/api/host/login',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({password:document.getElementById('p').value})});
const j=await r.json();if(j.ok)location.reload();else document.getElementById('e').textContent=j.error||'Error';};</script></body></html>
'''

PLAY_HTML = r'''<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<title>Scattergories</title>
<style>
:root{--bg:#f6ead0;--paper:#fffdf7;--ink:#1a1a1a;--muted:#6f6247;--yellow:#f7c600;--soft:#fff0a8}
*{box-sizing:border-box}[hidden]{display:none!important}
body{margin:0;font-family:"Chalkboard SE","Comic Sans MS","Comic Neue",system-ui,sans-serif;background:var(--bg);color:var(--ink);min-height:100vh}
.view{padding:18px 16px 40px;max-width:560px;margin:0 auto}
h1{margin:6px 0 2px;font-size:28px}h2{margin:4px 0 8px}
p.sub{color:var(--muted);margin:0 0 16px}
label{display:block;font-size:14px;color:var(--muted);margin:14px 0 6px;font-weight:700}
input{width:100%;font:inherit;font-size:18px;padding:13px 14px;border-radius:14px;border:3px solid var(--ink);background:var(--paper);color:var(--ink);outline:none}
input:focus{box-shadow:0 0 0 4px var(--yellow)}
input.bad{border-color:#d62839;background:#fff1f1}
#picker{display:grid;grid-template-columns:1fr 1fr;gap:10px}
.team{display:flex;justify-content:space-between;align-items:center;width:100%;margin:0;padding:13px 12px;font:inherit;font-size:16px;font-weight:700;color:var(--ink);background:var(--paper);border:3px solid var(--ink);border-left-width:14px;border-radius:14px;text-align:left;box-shadow:3px 3px 0 var(--ink)}
.team:active{transform:translate(2px,2px);box-shadow:1px 1px 0 var(--ink)}
.team[disabled]{opacity:.4;box-shadow:none}
.team small{font-weight:400;color:var(--muted)}
.err{color:#c1121f;min-height:22px;margin-top:8px;font-weight:700}
.bar{position:sticky;top:0;z-index:2;display:flex;align-items:center;gap:12px;padding:10px 12px;margin:-18px -16px 12px;background:#f6ead0ee;backdrop-filter:blur(6px);border-bottom:3px solid var(--ink)}
.letter{font-size:40px;font-weight:800;width:62px;height:62px;border-radius:14px;background:var(--yellow);color:var(--ink);border:3px solid var(--ink);display:flex;align-items:center;justify-content:center}
.bar .mid{flex:1;font-size:13px;color:var(--muted)}
.bar .mid b{display:block;color:var(--ink);font-size:16px}
.timer{font-size:34px;font-weight:800;font-variant-numeric:tabular-nums}
.timer.low{color:#d62839}
.q{margin:0 0 14px}.q label{margin:0 0 5px;font-size:15px;color:var(--ink)}
.q label span{display:inline-block;background:var(--yellow);border:2px solid var(--ink);border-radius:8px;min-width:26px;text-align:center;margin-right:8px;font-weight:800}
.saved{text-align:center;color:var(--muted);font-size:13px;margin-top:6px}
.badge{display:inline-block;padding:6px 14px;border-radius:99px;font-weight:700;border:3px solid var(--ink)}
.center{text-align:center;padding-top:30px}
.big{font-size:56px;margin:0}
.artbox{display:flex;gap:10px;justify-content:center;margin:6px 0 12px}
.artbox img{max-height:120px;max-width:44%;object-fit:contain}
button.link{background:none;border:0;color:var(--ink);font:inherit;font-size:16px;margin-top:22px;text-decoration:underline;font-weight:700}
.score{margin-top:26px;text-align:left}.score h3{margin:0 0 4px}
.score div{display:flex;justify-content:space-between;padding:9px 12px;border:3px solid var(--ink);border-left-width:12px;background:var(--paper);margin:8px 0;border-radius:10px;font-weight:700}
.snow{position:fixed;inset:0;pointer-events:none;overflow:hidden;z-index:0}.snow span{position:absolute;top:-30px;opacity:.22;animation:fall linear infinite}@keyframes fall{to{transform:translateY(110vh) rotate(360deg)}}section,.view{position:relative;z-index:1}
</style></head><body>

<div id="v-join" class="view" hidden>
  <h1>🎄 Scattergories ⛪ 🐶</h1><p class="sub">Christmas · Church · Snoopy edition</p>
  <div class="artbox"></div>
  <label for="name">Your name</label>
  <input id="name" maxlength="20" autocomplete="off" autocorrect="off" placeholder="e.g. Sam">
  <label>Pick your table</label>
  <div id="picker"></div><div class="err" id="err"></div>
</div>

<div id="v-wait" class="view" hidden><div class="center">
  <div class="artbox"></div><p class="big">&#9203;</p><h2>You're in, <span id="w-name"></span>!</h2>
  <p><span class="badge" id="w-team"></span></p>
  <p class="sub">Waiting for the host to start the round&hellip;</p>
  <div class="score" id="w-score"></div>
  <button class="link" id="switch">Switch table</button>
</div></div>

<div id="v-game" class="view" hidden>
  <div class="bar"><div class="letter" id="g-letter"></div>
    <div class="mid"><b id="g-team"></b>Answers save automatically</div>
    <div class="timer" id="g-timer">5:00</div></div>
  <div id="inputs"></div><div class="saved" id="saved"></div>
</div>

<div id="v-over" class="view" hidden><div class="center">
  <div class="artbox"></div><p class="big">&#9202;</p><h2>Round over!</h2>
  <p class="sub" id="o-msg">Your answers are in. Look up at the host's screen.</p>
  <p><span class="badge" id="o-team"></span></p>
  <div class="score" id="o-score"></div>
</div></div>

<script>
const $=s=>document.querySelector(s);
const ink=c=>{const n=parseInt(c.slice(1),16),r=n>>16,g=(n>>8)&255,b=n&255;return (r*299+g*587+b*114)/1000>150?'#1a1a1a':'#ffffff';};
let artKey='';function setArt(){const k=(st.art||[]).join('|');if(k===artKey)return;artKey=k;
  const h=(st.art||[]).map(u=>'<img src="'+esc(u)+'" alt="">').join('');document.querySelectorAll('.artbox').forEach(e=>e.innerHTML=h);}
const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
let pid=localStorage.getItem('sg_pid');
if(!pid){pid=Date.now().toString(36)+Math.random().toString(36).slice(2,10);localStorage.setItem('sg_pid',pid);}
let st=null,offset=0,changing=false,view='',builtRound=-1,myAnswers=[],flushed=false,saveTimer=null,pickerKey='';
$('#name').value=localStorage.getItem('sg_name')||'';

async function post(path,body){
  const r=await fetch(path,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)});
  return r.json();
}
function show(v){ if(view===v)return; view=v; document.querySelectorAll('.view').forEach(e=>e.hidden=e.id!=='v-'+v); window.scrollTo(0,0); }
const remaining=()=>st.ends_at-(Date.now()/1000+offset);
const fmt=r=>{r=Math.max(0,Math.ceil(r));return Math.floor(r/60)+':'+String(r%60).padStart(2,'0');};

async function poll(){
  try{
    const r=await fetch('/api/state?pid='+encodeURIComponent(pid));
    st=await r.json(); offset=st.now-Date.now()/1000; render();
  }catch(e){}
  setTimeout(poll,1000);
}

function scoreHtml(){
  const rows=st.teams.filter(t=>t.count>0||st.totals[t.idx]>0).map(t=>({t,p:st.totals[t.idx]})).sort((a,b)=>b.p-a.p);
  if(!st.round||!rows.some(r=>r.p>0))return '';
  return '<h3 style="margin:0 0 4px">Scoreboard</h3>'+rows.map(r=>`<div style="border-left-color:${r.t.color}"><span>${esc(r.t.name)}</span><b>${r.p}</b></div>`).join('');
}

function renderPicker(){
  const me=st.me;
  const key=JSON.stringify([st.teams,me&&me.team,st.cap]);
  if(key===pickerKey)return; pickerKey=key;
  $('#picker').innerHTML=st.teams.map(t=>{
    const mine=me&&me.team===t.idx, full=t.count>=st.cap&&!mine;
    return `<button class="team" data-t="${t.idx}" style="border-left-color:${t.color}" ${full?'disabled':''}>
      <span>${esc(t.name)}</span><small>${full?'full':t.count+' / '+st.cap}</small></button>`;
  }).join('');
}
$('#picker').addEventListener('click',async e=>{
  const b=e.target.closest('.team'); if(!b||b.disabled)return;
  const name=$('#name').value.trim();
  if(!name){$('#err').textContent='Type your name first';$('#name').focus();return;}
  localStorage.setItem('sg_name',name);
  const r=await post('/api/join',{pid,name,team:+b.dataset.t});
  $('#err').textContent=r.error||''; pickerKey='';
  if(!r.error){changing=false;}
  poll1();
});
$('#switch').onclick=()=>{changing=true;pickerKey='';render();};
async function poll1(){try{const r=await fetch('/api/state?pid='+encodeURIComponent(pid));st=await r.json();offset=st.now-Date.now()/1000;render();}catch(e){}}

function buildGame(){
  if(builtRound===st.round)return;
  builtRound=st.round; flushed=false;
  myAnswers=st.categories.map((_,i)=>(st.me.answers&&st.me.answers[i])||'');
  $('#g-letter').textContent=st.letter;
  $('#inputs').innerHTML=st.categories.map((c,i)=>`<div class="q"><label><span>${i+1}</span>${esc(c)}</label>
    <input data-i="${i}" autocomplete="off" autocorrect="off" autocapitalize="sentences" spellcheck="false" placeholder="${st.letter}&hellip;" value="${esc(myAnswers[i])}"></div>`).join('');
  document.querySelectorAll('#inputs input').forEach(markBad);
}
function markBad(inp){
  const v=inp.value.trim().replace(/^[^A-Za-z0-9]+/,'');
  inp.classList.toggle('bad',v.length>0&&v[0].toUpperCase()!==st.letter);
}
$('#inputs').addEventListener('input',e=>{
  const i=+e.target.dataset.i; myAnswers[i]=e.target.value; markBad(e.target);
  $('#saved').textContent='Saving\u2026'; clearTimeout(saveTimer); saveTimer=setTimeout(save,500);
});
async function save(){
  if(builtRound<0)return;
  try{const r=await post('/api/answers',{pid,round:builtRound,answers:myAnswers});
    if(r.ok)$('#saved').textContent='Saved \u2713';return r.ok;}catch(e){return false;}
}

function render(){
  setArt();
  const me=st.me;
  if(!me||me.team==null||changing){
    if(me&&!$('#name').value)$('#name').value=me.name;
    show('join'); renderPicker(); return;
  }
  const team=st.teams[me.team];
  const badge=(el)=>{el.textContent=team.name;el.style.background=team.color;el.style.color=ink(team.color);};
  if(st.phase==='playing'&&remaining()>0){
    buildGame(); show('game');
    $('#g-team').textContent=team.name+' \u00b7 '+me.name; return;
  }
  if(st.phase==='lobby'){
    show('wait'); $('#w-name').textContent=me.name; badge($('#w-team')); $('#w-score').innerHTML=scoreHtml(); return;
  }
  show('over'); badge($('#o-team'));
  $('#o-msg').textContent=st.phase==='review'?'The host is going over the answers.':'Your answers are in. Look up at the host\u2019s screen.';
  $('#o-score').innerHTML=scoreHtml();
}

setInterval(async()=>{
  if(!st)return;
  if(st.phase==='lobby'||!st.ends_at)return;
  const r=remaining();
  const t=$('#g-timer'); t.textContent=fmt(r); t.classList.toggle('low',r<=30);
  if(r<=0&&builtRound===st.round&&!flushed){
    clearTimeout(saveTimer);
    if(await save()||await save()){flushed=true;} else flushed=(r<-GRACE);
    if(navigator.vibrate)navigator.vibrate(250);
    render();
  } else if(r<=0&&view==='game'){render();}
},250);
const GRACE=8;
document.addEventListener('visibilitychange',()=>{if(document.hidden&&view==='game'){clearTimeout(saveTimer);save();}});
poll();
(function(){const s=document.createElement('div');s.className='snow';
for(let i=0;i<14;i++){const f=document.createElement('span');f.textContent=Math.random()<.65?'\u{1F43E}':'\u{1F9B4}';
f.style.left=Math.random()*100+'%';f.style.fontSize=(10+Math.random()*18)+'px';
f.style.animationDuration=(8+Math.random()*10)+'s';f.style.animationDelay=(-Math.random()*15)+'s';s.appendChild(f);}
document.body.appendChild(s);})();
</script></body></html>
'''

HOST_HTML = r'''<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Scattergories - Host</title>
<style>
:root{--bg:#f6ead0;--paper:#fffdf7;--ink:#1a1a1a;--muted:#6f6247;--yellow:#f7c600;--soft:#fff0a8}
*{box-sizing:border-box}[hidden]{display:none!important}
body{margin:0;font-family:"Chalkboard SE","Comic Sans MS","Comic Neue",system-ui,sans-serif;background:var(--bg);color:var(--ink);min-height:100vh}
section{padding:28px 40px}
button{font:inherit;cursor:pointer}
.btn{background:var(--yellow);color:var(--ink);border:3px solid var(--ink);border-radius:16px;padding:14px 28px;font-weight:800;font-size:22px;box-shadow:4px 4px 0 var(--ink)}
.btn:active{transform:translate(3px,3px);box-shadow:1px 1px 0 var(--ink)}
.btn.ghost{background:var(--paper);font-weight:700;font-size:17px;padding:10px 18px;box-shadow:3px 3px 0 var(--ink)}
.btn[disabled]{opacity:.4;cursor:default;box-shadow:none}
.title{text-align:center;font-size:clamp(30px,4.2vw,58px);margin:0 0 4px}
.subtitle{text-align:center;color:var(--muted);margin:0 0 14px;font-size:20px;font-weight:700}
.art{display:flex;gap:22px;justify-content:center;align-items:flex-end;margin:0 0 8px}.art img{max-height:160px;max-width:30%;object-fit:contain}
.packs{display:flex;gap:12px;justify-content:center;flex-wrap:wrap;margin:6px 0 14px}
.pack{background:var(--paper);border:3px solid var(--ink);color:var(--ink);border-radius:14px;padding:12px 22px;font-size:21px;font-weight:700;box-shadow:3px 3px 0 var(--ink)}
.pack small{opacity:.55;font-weight:400;margin-left:4px}
.pack.on{background:var(--yellow)}
.joinbox{text-align:center;margin:10px 0 24px}
.joinbox .t{color:var(--muted);font-size:22px;font-weight:700}
.joinbox .url{display:inline-block;margin:8px 0;padding:6px 28px;background:var(--paper);border:4px solid var(--ink);border-radius:20px;box-shadow:6px 6px 0 var(--ink);font-size:clamp(34px,6vw,72px);font-weight:800}
.joinbox .hint{color:var(--muted);font-size:16px}
.settings{display:flex;gap:22px;justify-content:center;flex-wrap:wrap;margin:10px 0 26px;color:var(--muted);font-weight:700}
.settings input{width:78px;font:inherit;font-size:20px;padding:8px 10px;border-radius:10px;border:3px solid var(--ink);background:var(--paper);color:var(--ink);margin-left:8px}
.teams{display:grid;grid-template-columns:repeat(auto-fit,minmax(210px,1fr));gap:16px}
.tcard{background:var(--paper);border:3px solid var(--ink);border-top:14px solid;border-radius:16px;padding:12px 16px;min-height:110px;box-shadow:4px 4px 0 var(--ink)}
.tcard h3{margin:0 0 8px;display:flex;justify-content:space-between;font-size:22px}.tcard h3 small{color:var(--muted);font-weight:400}
.chip{display:inline-flex;align-items:center;gap:6px;background:var(--soft);border:2px solid var(--ink);border-radius:99px;padding:4px 12px;margin:3px 4px 3px 0;font-size:17px}
.chip i{font-style:normal;color:#c1121f;cursor:pointer;font-weight:800}
.row{display:flex;gap:14px;justify-content:center;margin-top:28px;flex-wrap:wrap}
.hint2{text-align:center;color:var(--muted);margin-top:14px;font-size:16px}
.lscore{margin:26px auto 0;max-width:420px}
.srow{display:flex;justify-content:space-between;padding:9px 14px;border:3px solid var(--ink);border-left-width:14px;background:var(--paper);margin:8px 0;border-radius:10px;font-size:20px;font-weight:700}
/* game */
.ghead{display:flex;align-items:center;gap:30px;margin-bottom:22px}
.gletter{font-size:clamp(90px,14vw,190px);line-height:1;font-weight:900;width:1.05em;height:1.05em;border-radius:.16em;background:var(--yellow);color:var(--ink);border:5px solid var(--ink);box-shadow:6px 6px 0 var(--ink);display:flex;align-items:center;justify-content:center}
.gmid{flex:1;text-align:center}.gmid .rd{color:var(--muted);font-size:24px;font-weight:700}
.gtimer{font-size:clamp(70px,12vw,170px);font-weight:900;font-variant-numeric:tabular-nums;line-height:1}
.gtimer.low{color:#d62839}.gtimer.done{color:#d62839;animation:pulse 1s infinite}
@keyframes pulse{50%{opacity:.45}}
.cats{display:grid;grid-template-columns:repeat(auto-fit,minmax(340px,1fr));gap:14px}
.cat{background:var(--paper);border:3px solid var(--ink);border-radius:14px;box-shadow:3px 3px 0 var(--ink);padding:14px 18px;font-size:clamp(20px,2.2vw,30px);font-weight:700;display:flex;gap:14px;align-items:center}
.cat span{background:var(--yellow);color:var(--ink);border:3px solid var(--ink);border-radius:10px;min-width:44px;height:44px;display:flex;align-items:center;justify-content:center;font-weight:800;font-size:22px}
.prog{margin-top:22px;display:flex;gap:14px;flex-wrap:wrap;color:var(--muted);font-size:16px}
.prog div{background:var(--paper);border:2px solid var(--ink);border-left-width:10px;padding:8px 14px;border-radius:12px}
.done-p{color:#1b7f3b;font-weight:700}
/* review */
.rtop{display:flex;align-items:center;gap:18px;margin-bottom:18px}
.rtop h2{flex:1;margin:0;font-size:clamp(24px,3.2vw,44px)}
.rtop .lt{background:var(--yellow);color:var(--ink);border:3px solid var(--ink);border-radius:12px;padding:2px 16px;font-weight:900;margin-right:12px}
.rbody{display:grid;grid-template-columns:230px 1fr;gap:20px}
nav .n{padding:9px 12px;border:2px solid transparent;border-radius:10px;margin-bottom:4px;cursor:pointer;color:var(--muted);font-size:15px;display:flex;gap:8px;font-weight:700}
nav .n b{color:var(--ink)}nav .n.cur{background:var(--yellow);color:var(--ink);border-color:var(--ink)}
.rteams{display:grid;grid-template-columns:repeat(auto-fit,minmax(240px,1fr));gap:14px;align-content:start}
.rcard{background:var(--paper);border:3px solid var(--ink);border-top:14px solid;border-radius:16px;padding:12px;min-height:110px;box-shadow:4px 4px 0 var(--ink)}
.rcard h3{margin:2px 4px 10px;font-size:20px}
.ans{display:block;width:100%;text-align:left;border:3px solid var(--ink);border-radius:12px;padding:10px 14px;margin-bottom:8px;color:var(--ink)}
.ans b{display:block;font-size:clamp(20px,2.2vw,30px)}.ans small{opacity:.8;font-size:14px}
.ans.ok{background:#d4f2c9}.ans.no{background:#eee3c8;color:#8a7c5a;border-style:dashed}.ans.no b{text-decoration:line-through}
.empty{color:#a39363;padding:6px 8px}
.scorebar{display:flex;gap:12px;flex-wrap:wrap;margin-top:22px}
.scorebar div{background:var(--paper);border:3px solid var(--ink);border-left-width:14px;border-radius:10px;padding:8px 16px;font-size:20px;font-weight:700}
.scorebar b{font-size:26px;margin-left:8px}.scorebar small{color:var(--muted);margin-left:8px;font-weight:400}
#denied{padding:60px;text-align:center;font-size:22px}
.snow{position:fixed;inset:0;pointer-events:none;overflow:hidden;z-index:0}.snow span{position:absolute;top:-30px;opacity:.22;animation:fall linear infinite}@keyframes fall{to{transform:translateY(110vh) rotate(360deg)}}section,.view{position:relative;z-index:1}
</style></head><body>
<div id="denied" hidden>This page only works on the computer running the server.</div>

<section id="v-lobby" hidden>
  <h1 class="title">🎄 Scattergories ⛪ 🐶</h1><p class="subtitle">Pick your category packs, then start when everyone is in</p>
  <div class="art" id="art"></div>
  <div class="packs" id="packs"></div>
  <div class="joinbox"><div class="t">Join on your phone (same wifi)</div><div class="url" id="url"></div>
    <div class="hint">Enter your name, then pick your table (up to 5 per table)</div><div class="hint" id="otherurls"></div></div>
  <div class="settings">
    <label>Tables<input id="s-teams" type="number" min="2" max="20"></label>
    <label>Categories<input id="s-cats" type="number" min="5" max="25"></label>
    <label>Minutes<input id="s-min" type="number" min="0.5" max="30" step="0.5"></label>
  </div>
  <div class="teams" id="teams"></div>
  <div class="row"><button class="btn" id="start">Start round</button>
    <button class="btn ghost" id="reset">Reset game</button></div>
  <div class="hint2" id="starthint"></div>
  <div class="lscore" id="lscore"></div>
</section>

<section id="v-game" hidden>
  <div class="ghead"><div class="gletter" id="letter"></div>
    <div class="gmid"><div class="rd" id="rd"></div><div class="gtimer" id="timer"></div></div>
    <button class="btn" id="gbtn"></button></div>
  <div class="cats" id="cats"></div>
  <div class="prog" id="prog"></div>
</section>

<section id="v-review" hidden>
  <div class="rtop"><h2><span class="lt" id="rl"></span><span id="rtitle"></span></h2>
    <button class="btn ghost" id="prev">&larr; Prev</button><button class="btn ghost" id="next">Next &rarr;</button></div>
  <div class="rbody"><nav id="rnav"></nav><div class="rteams" id="rteams"></div></div>
  <div class="scorebar" id="scorebar"></div>
  <div class="row"><button class="btn" id="nextround">Finish round &amp; go to lobby</button></div>
  <p style="text-align:center;color:#7fa892;font-size:14px">Click an answer to toggle whether it counts. Answers with the wrong letter or matching another team are auto-excluded.</p>
</section>

<script>
const $=s=>document.querySelector(s);
const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
let st=null,offset=0,view='',beepedRound=-1;
async function api(path,body){const r=await fetch(path,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body||{})});return r.json();}
async function refresh(){
  try{const r=await fetch('/api/host/state');if(r.status===403){$('#denied').hidden=false;return false;}
    st=await r.json();offset=st.now-Date.now()/1000;render();}catch(e){}
  return true;
}
(async function loop(){ if(await refresh()!==false) setTimeout(loop,800); })();

function show(v){ if(view===v)return;view=v;['lobby','game','review'].forEach(x=>$('#v-'+x).hidden=x!==v); }
const remaining=()=>st.ends_at-(Date.now()/1000+offset);
const fmt=r=>{r=Math.max(0,Math.ceil(r));return Math.floor(r/60)+':'+String(r%60).padStart(2,'0');};

function render(){
  if(st.phase==='lobby'){show('lobby');renderLobby();}
  else if(st.phase==='review'){show('review');renderReview();}
  else {show('game');renderGame();}
}
function setVal(id,v){const e=$(id);if(document.activeElement!==e)e.value=v;}
function scoreRows(){
  const rows=st.teams.filter(t=>t.count>0||st.totals[t.idx]>0).map(t=>({t,p:st.totals[t.idx]})).sort((a,b)=>b.p-a.p);
  return rows.some(r=>r.p>0)?'<h3 style="text-align:center">Scoreboard after '+st.round+' round'+(st.round>1?'s':'')+'</h3>'+
    rows.map(r=>`<div class="srow" style="border-left-color:${r.t.color}"><span>${esc(r.t.name)}</span><b>${r.p}</b></div>`).join(''):'';
}
let artKey='';function setArt(){const k=(st.art||[]).join('|');if(k===artKey)return;artKey=k;
  $('#art').innerHTML=(st.art||[]).map(u=>'<img src="'+esc(u)+'" alt="">').join('');}
const cfg=()=>({teams:$('#s-teams').value,cats:$('#s-cats').value,minutes:$('#s-min').value,packs:st.settings.packs});
function renderPacks(){
  const on=new Set(st.settings.packs);
  $('#packs').innerHTML=st.packs.map(p=>`<button class="pack ${on.has(p.id)?'on':''}" data-id="${p.id}">${p.emoji} ${esc(p.label)}<small>${p.count}</small></button>`).join('');
}
$('#packs').addEventListener('click',e=>{const b=e.target.closest('.pack');if(!b)return;
  const on=new Set(st.settings.packs);
  if(on.has(b.dataset.id)){if(on.size>1)on.delete(b.dataset.id);}else on.add(b.dataset.id);
  api('/api/host/config',{...cfg(),packs:[...on]}).then(refresh);});
function renderLobby(){
  setArt();
  $('#url').textContent=st.url;
  $('#otherurls').textContent=(st.other_urls&&st.other_urls.length)?'Page not loading on a phone? Try '+st.other_urls.join('  or  '):'';
  setVal('#s-teams',st.settings.teams);setVal('#s-cats',st.settings.cats);setVal('#s-min',st.settings.minutes);
  $('#teams').innerHTML=st.teams.map(t=>{
    const ps=st.players.filter(p=>p.team===t.idx);
    return `<div class="tcard" style="border-top-color:${t.color}"><h3>${esc(t.name)}<small>${ps.length} / ${st.cap}</small></h3>`+
      ps.map(p=>`<span class="chip">${esc(p.name)}<i data-kick="${p.pid}" title="Remove">&times;</i></span>`).join('')+'</div>';
  }).join('');
  const un=st.players.filter(p=>p.team==null);
  if(un.length)$('#teams').innerHTML+=`<div class="tcard" style="border-top-color:#999"><h3>Choosing a table&hellip;</h3>`+
    un.map(p=>`<span class="chip">${esc(p.name)}<i data-kick="${p.pid}">&times;</i></span>`).join('')+'</div>';
  const np=st.players.filter(p=>p.team!=null).length;
  $('#starthint').textContent=np?np+' player'+(np>1?'s':'')+' ready':'No players yet \u2014 you can still start to preview the screen';
  renderPacks();
  $('#lscore').innerHTML=scoreRows();
}
['#s-teams','#s-cats','#s-min'].forEach(id=>$(id).addEventListener('change',()=>
  api('/api/host/config',cfg()).then(refresh)));
$('#teams').addEventListener('click',e=>{const k=e.target.dataset.kick;if(k)api('/api/host/kick',{pid:k}).then(refresh);});
$('#start').onclick=()=>api('/api/host/start').then(refresh);
$('#reset').onclick=()=>{if(confirm('Reset everything (players, teams and scores)?'))api('/api/host/reset').then(refresh);};

function renderGame(){
  $('#letter').textContent=st.letter;$('#rd').textContent='Round '+st.round+' \u00b7 Letter '+st.letter;
  $('#cats').innerHTML=st.categories.map((c,i)=>`<div class="cat"><span>${i+1}</span>${esc(c)}</div>`).join('');
  $('#prog').innerHTML=st.teams.filter(t=>t.count>0).map(t=>{
    const ps=st.players.filter(p=>p.team===t.idx);
    return `<div style="border-left-color:${t.color}"><b>${esc(t.name)}</b> `+ps.map(p=>`<span class="${p.filled?'done-p':''}">${esc(p.name)}${p.filled?' \u2713':''}</span>`).join(', ')+'</div>';
  }).join('');
  const over=st.phase!=='playing';
  const b=$('#gbtn');
  b.textContent=over?'Review answers \u2192':'End round now';
  b.onclick=()=>api(over?'/api/host/review':'/api/host/end').then(refresh);
}
function tickTimer(){
  if(!st||view!=='game')return;
  const r=remaining(),t=$('#timer');
  if(r<=0){t.textContent="Time's up!";t.style.fontSize='.55em';t.className='gtimer done';
    if(beepedRound!==st.round){beepedRound=st.round;beep();}}
  else{t.style.fontSize='';t.textContent=fmt(r);t.className='gtimer'+(r<=30?' low':'');}
}
setInterval(tickTimer,200);
function beep(){try{const c=new (window.AudioContext||window.webkitAudioContext)();
  [0,.35,.7].forEach(d=>{const o=c.createOscillator(),g=c.createGain();o.frequency.value=880;o.connect(g);g.connect(c.destination);
    g.gain.setValueAtTime(.25,c.currentTime+d);g.gain.exponentialRampToValueAtTime(.001,c.currentTime+d+.28);o.start(c.currentTime+d);o.stop(c.currentTime+d+.3);});}catch(e){}}

function renderReview(){
  const r=st.review,i=st.review_idx,n=st.categories.length;
  $('#rl').textContent=st.letter;$('#rtitle').textContent=(i+1)+'. '+st.categories[i];
  $('#rnav').innerHTML=st.categories.map((c,k)=>`<div class="n ${k===i?'cur':''}" data-i="${k}"><b>${k+1}</b>${esc(c)}</div>`).join('');
  $('#rteams').innerHTML=st.teams.filter(t=>t.count>0).map(t=>{
    const es=r.cats[i].filter(e=>e.team===t.idx);
    return `<div class="rcard" style="border-top-color:${t.color}"><h3>${esc(t.name)}</h3>`+
      (es.length?es.map(e=>`<button class="ans ${e.counted?'ok':'no'}" data-pid="${e.pid}"><b>${esc(e.text)}</b><small>${esc(e.name)}${e.note?' \u00b7 '+esc(e.note):''}</small></button>`).join(''):'<div class="empty">\u2014</div>')+'</div>';
  }).join('');
  const rows=st.teams.filter(t=>t.count>0).map(t=>({t,r:r.scores[t.idx],tot:st.totals[t.idx]+r.scores[t.idx]})).sort((a,b)=>b.tot-a.tot);
  $('#scorebar').innerHTML=rows.map(x=>`<div style="border-left-color:${x.t.color}">${esc(x.t.name)}<b>+${x.r}</b><small>total ${x.tot}</small></div>`).join('');
  $('#prev').disabled=i===0;$('#next').disabled=i===n-1;
}
function setIdx(i){const n=st.categories.length;i=Math.max(0,Math.min(n-1,i));st.review_idx=i;renderReview();api('/api/host/idx',{idx:i});}
$('#prev').onclick=()=>setIdx(st.review_idx-1);$('#next').onclick=()=>setIdx(st.review_idx+1);
$('#rnav').addEventListener('click',e=>{const n=e.target.closest('.n');if(n)setIdx(+n.dataset.i);});
$('#rteams').addEventListener('click',e=>{const b=e.target.closest('.ans');if(b)api('/api/host/flip',{pid:b.dataset.pid,idx:st.review_idx}).then(refresh);});
$('#nextround').onclick=()=>api('/api/host/next').then(refresh);
document.addEventListener('keydown',e=>{if(view==='review'){if(e.key==='ArrowRight')setIdx(st.review_idx+1);if(e.key==='ArrowLeft')setIdx(st.review_idx-1);}});
(function(){const s=document.createElement('div');s.className='snow';
for(let i=0;i<26;i++){const f=document.createElement('span');f.textContent=Math.random()<.65?'\u{1F43E}':'\u{1F9B4}';
f.style.left=Math.random()*100+'%';f.style.fontSize=(10+Math.random()*18)+'px';
f.style.animationDuration=(8+Math.random()*10)+'s';f.style.animationDelay=(-Math.random()*15)+'s';s.appendChild(f);}
document.body.appendChild(s);})();
</script></body></html>
'''


if __name__ == "__main__":
    os.makedirs(ART_DIR, exist_ok=True)
    srv = ThreadingHTTPServer(("0.0.0.0", PORT), Handler)
    srv.daemon_threads = True
    print("\n  Scattergories is running!\n")
    if HOST_PASSWORD:
        print("  Cloud mode: host screen is at /host and asks for the host password.")
    print("  Host screen (open on this computer): http://localhost:%d/host" % PORT)
    if PUBLIC_URL:
        print("  Players join at (tunnel):            %s\n" % PUBLIC_URL)
    else:
        print("  Players join at (same wifi):         http://%s:%d" % (LAN_IP, PORT))
        for ip in LAN_IPS[1:]:
            print("    (if that one fails, try)           http://%s:%d" % (ip, PORT))
        print("\n  Phones can't connect on public/guest wifi? See the notes in the app folder, or run with a tunnel:")
        print("    cloudflared tunnel --url http://localhost:%d   then   python3 server.py --url=https://<the address it prints>\n" % PORT)
    print("  Your own images (Snoopy, Woodstock, ...): drop them in  %s" % ART_DIR)
    print("  Press Ctrl+C to stop.\n")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\nBye!")
