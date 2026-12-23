#!/usr/bin/env python3
"""
HDD Catalog & Consolidation Tool
=================================
Catalogs files across multiple external HDDs into one searchable SQLite database
(no need to have every drive plugged in at once to know what's on it), and
suggests consolidation opportunities based on folder-name similarity across drives.

USAGE
  python3 catalog.py scan <drive_path> --label <DRIVE_LABEL>
  python3 catalog.py search <keyword>
  python3 catalog.py report
  python3 catalog.py groups [--threshold 0.72] [--min-drives 2]
  python3 catalog.py dedup [--min-size-mb 1]
  python3 catalog.py reclaim [--junk] [--big-old] [--by-type]
  python3 catalog.py reclaim --move-plan [--target-free 15] [--md แผน.md]
  python3 catalog.py open <drive_label> [relpath] [--set-path PATH]
  python3 catalog.py serve [--port 8765] [--no-browser]
  python3 catalog.py mcp                      # MCP server (stdio) สำหรับ AI
  python3 catalog.py export-obsidian <vault_folder>

  Global option --db <path>  (default: catalog.db in current directory)
  Put --db BEFORE the subcommand, e.g.:
    python3 catalog.py --db /path/to/catalog.db scan /Volumes/WD-4TB-01 --label WD-4TB-01

WORKFLOW
  1. Plug in a drive. Run `scan` on it with a label you'll reuse every time
     (write the label on a sticker on the physical drive).
  2. Repeat for every drive you own, whenever convenient (doesn't need to be
     the same session).
  3. `search <keyword>` works even with the drive unplugged - it tells you
     WHICH drive has the file, so you know what to go plug in. Once it IS
     plugged in, `open <label> <relpath>` (or the button in the web UI) jumps
     straight to the real folder in Finder.
  4. `groups` looks for folders with similar names living on different drives
     and suggests which one to consolidate onto.
  5. `export-obsidian` writes one markdown note per drive into your vault so
     you can browse/search the catalog from Obsidian itself.
"""
__version__ = "1.7.0"

import argparse
import base64
import json
import os
import re
import sqlite3
import shutil
import subprocess
import sys
import threading
import time
import difflib
import webbrowser
import zipfile
import tempfile
import unicodedata
import urllib.request
from collections import defaultdict

DB_DEFAULT = "catalog.db"
SKIP_DIRS = {".Trash", "$RECYCLE.BIN", ".Spotlight-V100", ".fseventsd", ".TemporaryItems",
             "System Volume Information"}
SKIP_FILES = {".DS_Store", "Thumbs.db", "desktop.ini"}


def human_size(n):
    n = float(n or 0)
    for unit in ["B", "KB", "MB", "GB", "TB"]:
        if abs(n) < 1024:
            return f"{n:.0f}{unit}" if unit == "B" else f"{n:.1f}{unit}"
        n /= 1024
    return f"{n:.1f}PB"


def get_conn(db_path):
    conn = sqlite3.connect(db_path)
    # web UI queries and a background scan may hit the DB at the same moment -
    # wait instead of throwing "database is locked" (no-op for plain CLI use)
    conn.execute("PRAGMA busy_timeout=10000")
    # WAL: readers keep working while a long scan transaction writes
    # (rollback-journal mode locked the whole UI during big scans);
    # NORMAL sync is the standard WAL pairing - safe for a rebuildable catalog
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA synchronous=NORMAL")
    conn.execute("""CREATE TABLE IF NOT EXISTS files (
        drive_label TEXT, relpath TEXT, filename TEXT, ext TEXT,
        size INTEGER, mtime REAL, depth1 TEXT, scanned_at REAL,
        PRIMARY KEY (drive_label, relpath)
    )""")
    conn.execute("""CREATE TABLE IF NOT EXISTS drives (
        drive_label TEXT PRIMARY KEY, total_bytes INTEGER, free_bytes INTEGER, last_scanned REAL
    )""")
    # where each drive was last seen, for "go to folder". Deliberately its own
    # table and not a column on drives: an older HDDCAT writes that row with a
    # positional INSERT ... VALUES (?,?,?,?), which an extra column would break
    # for anyone who runs a previous version against this catalog.
    conn.execute("""CREATE TABLE IF NOT EXISTS drive_paths (
        drive_label TEXT PRIMARY KEY, mount_path TEXT
    )""")
    return conn


def scan_drive(db_path, drive_path, label, progress=None):
    """Core scan logic (shared by CLI and web UI). Opens its own connection so it
    can run in a background thread. Calls progress(count) every 5000 files.
    Returns a stats dict; raises ValueError if drive_path is not a directory, or
    if the drive disappears mid-scan - in which case the catalog is rolled back,
    because a half-finished scan that looks finished is worse than no scan."""
    drive_path = os.path.abspath(drive_path)
    if not os.path.isdir(drive_path):
        raise ValueError(f"ไม่พบ path {drive_path}")
    conn = get_conn(db_path)
    t0 = time.time()
    conn.execute("DELETE FROM files WHERE drive_label=?", (label,))
    count = 0
    total_bytes = 0
    unreadable = 0
    unreadable_sample = []

    def _unreadable(what):
        # something we could not read: a folder os.walk could not open, or a
        # file os.stat refused. Both used to be swallowed, so a scan stopped
        # short by permissions reported a clean, complete-looking catalog.
        nonlocal unreadable
        unreadable += 1
        if len(unreadable_sample) < 20:
            unreadable_sample.append(what)

    for root, dirs, files in os.walk(
            drive_path, onerror=lambda e: _unreadable(getattr(e, "filename", None) or str(e))):
        dirs[:] = [d for d in dirs if d not in SKIP_DIRS and not d.startswith(".")]
        for fname in files:
            if fname in SKIP_FILES:
                continue
            full = os.path.join(root, fname)
            try:
                st = os.stat(full)
            except OSError:
                _unreadable(full)
                continue
            # HFS+ hands back decomposed names (e = e + combining acute) while
            # APFS keeps whatever was typed, usually composed. Store one form or
            # "Cafe_Wedding" copied between two drives is two different strings:
            # invisible to the duplicate finder, and unfindable from a search box
            # that composes. Thai is unaffected (no canonical decomposition);
            # accented Latin, Japanese and Korean are the ones that bite.
            relpath = unicodedata.normalize("NFC", os.path.relpath(full, drive_path))
            fname = unicodedata.normalize("NFC", fname)
            parts = relpath.split(os.sep)
            depth1 = parts[0] if len(parts) > 1 else ""
            ext = os.path.splitext(fname)[1].lower()
            conn.execute(
                "INSERT OR REPLACE INTO files VALUES (?,?,?,?,?,?,?,?)",
                (label, relpath, fname, ext, st.st_size, st.st_mtime, depth1, time.time())
            )
            count += 1
            total_bytes += st.st_size
            if count % 5000 == 0 and progress:
                progress(count)
    if not os.path.isdir(drive_path):
        # unplugged mid-scan: os.walk just stops early and we would happily
        # write "scanned today, N files". Nothing is committed yet, so rolling
        # back leaves the previous catalog for this drive exactly as it was.
        conn.rollback()
        conn.close()
        raise ValueError(f"ไดรฟ์หายไประหว่างสแกน ({drive_path}) — catalog เดิมยังอยู่ครบ")
    try:
        usage = shutil.disk_usage(drive_path)
        disk_total, disk_free = usage.total, usage.free
    except OSError:
        # keep the capacity we already knew rather than blanking it: NULL here
        # drops the drive out of the move planner and the home page totals
        row = conn.execute(
            "SELECT total_bytes, free_bytes FROM drives WHERE drive_label=?",
            (label,)).fetchone()
        disk_total, disk_free = (row[0], row[1]) if row else (None, None)
    conn.execute("INSERT OR REPLACE INTO drives VALUES (?,?,?,?)",
                 (label, disk_total, disk_free, time.time()))
    # remember where the drive was mounted so "go to folder" can jump straight
    # there next time it is plugged in
    conn.execute("INSERT OR REPLACE INTO drive_paths VALUES (?,?)", (label, drive_path))
    conn.commit()
    conn.close()
    return {"files": count, "bytes": total_bytes, "seconds": time.time() - t0,
            "disk_total": disk_total, "disk_free": disk_free,
            "unreadable": unreadable, "unreadable_sample": unreadable_sample}


def cmd_scan(args):
    drive_path = os.path.abspath(args.drive_path)
    if not os.path.isdir(drive_path):
        print(f"ERROR: ไม่พบ path {drive_path}")
        sys.exit(1)
    label = args.label
    print(f"Scanning {drive_path} as '{label}' ...")
    res = scan_drive(args.db, drive_path, label,
                     progress=lambda c: print(f"  ...{c} files so far"))
    print(f"Done: {res['files']} files, {human_size(res['bytes'])} cataloged in {res['seconds']:.1f}s")
    if res["disk_total"]:
        print(f"Drive capacity: {human_size(res['disk_total'])} total, {human_size(res['disk_free'])} free "
              f"({res['disk_free']/res['disk_total']*100:.0f}% free)")
    if res["unreadable"]:
        print(f"WARNING: อ่านไม่ได้ {res['unreadable']} รายการ - catalog ของไดรฟ์นี้ไม่ครบ")
        for w in res["unreadable_sample"]:
            print(f"  - {w}")
        if res["unreadable"] > len(res["unreadable_sample"]):
            print(f"  ... และอีก {res['unreadable'] - len(res['unreadable_sample'])} รายการ")


def _search_where(keyword):
    """WHERE fragment + params matching a keyword as literal text.

    Matches both Unicode forms: new scans store NFC, but a catalog built before
    that still holds the NFD names an HFS+ drive reports, and nobody should have
    to rescan 40 drives to find their own files.

    % and _ are LIKE wildcards. Left raw, a search for "shot_001" also matched
    shot0001 and shotX001, and a lone "%" matched the entire catalog - the one
    thing a file search must never do quietly. They are escaped here instead."""
    forms = [keyword]
    for f in ("NFC", "NFD"):
        n = unicodedata.normalize(f, keyword)
        if n not in forms:
            forms.append(n)
    where = " OR ".join(
        ["filename LIKE ? ESCAPE '\\' OR relpath LIKE ? ESCAPE '\\'"] * len(forms))
    params = []
    for f in forms:
        lit = f.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")
        params += ["%%%s%%" % lit, "%%%s%%" % lit]
    return where, params


def count_search_files(conn, keyword):
    """How many files match, ignoring any display limit."""
    where, params = _search_where(keyword)
    return conn.execute(
        "SELECT COUNT(*) FROM files WHERE " + where, params).fetchone()[0]


def search_files(conn, keyword, limit=None):
    """Shared search logic (CLI + web). Returns rows of (drive_label, relpath, size, mtime)."""
    where, params = _search_where(keyword)
    sql = ("SELECT drive_label, relpath, size, mtime FROM files WHERE " + where +
           " ORDER BY drive_label, relpath")
    if limit:
        sql += f" LIMIT {int(limit)}"
    return conn.execute(sql, params).fetchall()


def cmd_search(args):
    conn = get_conn(args.db)
    rows = search_files(conn, args.keyword)
    if not rows:
        print("ไม่เจอไฟล์ที่ตรงกับคำค้นหา")
        return
    print(f"เจอ {len(rows)} ไฟล์:\n")
    for drive_label, relpath, size, mtime in rows:
        mdate = time.strftime("%Y-%m-%d", time.localtime(mtime))
        print(f"[{drive_label}] {relpath}  ({human_size(size)}, {mdate})")


def drives_overview(conn):
    """Shared per-drive summary (CLI report + web drive cards). Returns list of dicts."""
    drives = conn.execute(
        "SELECT drive_label, total_bytes, free_bytes, last_scanned FROM drives ORDER BY drive_label"
    ).fetchall()
    out = []
    for label, total_bytes, free_bytes, last_scanned in drives:
        n, s = conn.execute(
            "SELECT COUNT(*), COALESCE(SUM(size),0) FROM files WHERE drive_label=?", (label,)
        ).fetchone()
        out.append({"label": label, "total_bytes": total_bytes, "free_bytes": free_bytes,
                    "last_scanned": last_scanned, "files": n, "bytes": s})
    return out


# ---------------------------------------------------------------- go to folder
# The catalog stores (drive_label, relpath) only - never an absolute path - so a
# drive can be cataloged once and browsed forever with it unplugged. To actually
# open a folder we have to find where that drive lives *right now*.

_TOPS_CACHE = {}
# the server answers requests on threads, and every one of them can reach this
# cache. Without the lock, `key in cache` followed by `cache[key]` races the
# clear() below and raises KeyError - a 500 on /api/drives, rare enough to look
# like a fluke. Same pattern as _RECLAIM_CACHE_LOCK.
_TOPS_CACHE_LOCK = threading.Lock()


def drive_top_entries(conn, label):
    """Biggest top-level names on a drive - used as a fingerprint to check that
    a candidate path really is this drive and not some other volume that
    happens to share its name. Cached per scan (drives.last_scanned)."""
    stamp = conn.execute("SELECT last_scanned FROM drives WHERE drive_label=?",
                         (label,)).fetchone()
    key = (label, stamp[0] if stamp else None)
    with _TOPS_CACHE_LOCK:
        hit = _TOPS_CACHE.get(key)
    if hit is not None:
        return hit
    tops = [r[0] for r in conn.execute(
        "SELECT depth1 FROM files WHERE drive_label=? AND depth1 != '' "
        "GROUP BY depth1 ORDER BY COUNT(*) DESC LIMIT 10", (label,))]
    if not tops:
        # everything sits loose in the root - fingerprint with filenames instead
        tops = [r[0] for r in conn.execute(
            "SELECT filename FROM files WHERE drive_label=? LIMIT 10", (label,))]
    # the volume poll asks about every drive - keep them all, but don't let a
    # long-running server grow this without bound (stale scan stamps pile up)
    with _TOPS_CACHE_LOCK:
        if len(_TOPS_CACHE) > 64:
            _TOPS_CACHE.clear()
        _TOPS_CACHE[key] = tops
    return tops


def resolve_drive_mount(conn, label):
    """Where is this drive mounted right now? Returns a path, or None if it is
    not plugged in. Tries the path seen at scan time first, then /Volumes/<label>
    (which is what older catalogs, scanned before mount_path existed, rely on)."""
    cands = []
    row = conn.execute("SELECT mount_path FROM drive_paths WHERE drive_label=?",
                       (label,)).fetchone()
    if row and row[0]:
        cands.append(row[0])
    vol = os.path.join("/Volumes", label)
    if vol not in cands:
        cands.append(vol)
    tops = None
    for cand in cands:
        if not os.path.isdir(cand):
            continue
        if tops is None:
            tops = drive_top_entries(conn, label)
        # nothing cataloged yet = nothing to disprove, accept the path
        if not tops or any(os.path.exists(os.path.join(cand, t)) for t in tops):
            return cand
    return None


def remember_drive_mount(conn, label, path):
    """Teach the catalog where a drive lives, without a full rescan. Refuses a
    path whose contents don't look like that drive."""
    path = os.path.abspath(os.path.expanduser(path))
    if not os.path.isdir(path):
        raise ValueError(f"ไม่พบโฟลเดอร์ {path}")
    if not conn.execute("SELECT 1 FROM drives WHERE drive_label=?", (label,)).fetchone():
        raise ValueError(f"ไม่มีไดรฟ์ '{label}' ใน catalog")
    tops = drive_top_entries(conn, label)
    if tops and not any(os.path.exists(os.path.join(path, t)) for t in tops):
        raise ValueError(f"{path} ไม่มีโฟลเดอร์ของไดรฟ์ '{label}' อยู่เลย — path ผิดลูกหรือเปล่า")
    conn.execute("INSERT OR REPLACE INTO drive_paths VALUES (?,?)", (label, path))
    conn.commit()
    return path


def folder_to_relpath(folder):
    """Library rows use two display-only bucket names that are not real folders."""
    if not folder or folder == "(root)":
        return ""
    tail = os.sep + "(loose files)"
    if folder.endswith(tail):
        return folder[:-len(tail)]
    return folder


def locate_on_drive(conn, label, relpath=""):
    """(drive label, catalog relpath) -> a real path to open.

    Returns a dict with ok/path/exact, or ok=False + reason:
      not_plugged   - the drive isn't mounted anywhere we can find
      outside_drive - relpath escaped the drive root (never happens from the UI)
    A folder that was renamed or moved since the scan falls back to the nearest
    parent that still exists, flagged with exact=False."""
    mount = resolve_drive_mount(conn, label)
    if not mount:
        return {"ok": False, "reason": "not_plugged",
                "error": f"ยังไม่ได้เสียบไดรฟ์ '{label}' (หรือ HDDCAT ยังไม่รู้ว่ามันอยู่ที่ไหน)"}
    root = os.path.realpath(mount)
    rel = (relpath or "").strip().strip("/").strip(os.sep)
    target = os.path.realpath(os.path.join(root, rel)) if rel else root
    if target != root and not target.startswith(root + os.sep):
        return {"ok": False, "reason": "outside_drive", "error": "path หลุดออกนอกไดรฟ์"}
    exact = os.path.exists(target)
    if not exact:
        probe = os.path.dirname(target)
        while len(probe) > len(root) and not os.path.exists(probe):
            probe = os.path.dirname(probe)
        target = probe if os.path.exists(probe) else root
    return {"ok": True, "mount": mount, "path": target, "exact": exact}


_TRANSLATED = None


def running_translated():
    """True when this process is running under Rosetta. Worth knowing: `open`
    called from a translated process never returns from LaunchServices, so the
    reveal silently does nothing. Better to say so than to claim success."""
    global _TRANSLATED
    if _TRANSLATED is None:
        _TRANSLATED = False
        if sys.platform == "darwin":
            try:
                out = subprocess.run(["sysctl", "-n", "sysctl.proc_translated"],
                                     capture_output=True, text=True, timeout=5)
                _TRANSLATED = out.stdout.strip() == "1"
            except Exception:
                pass
    return _TRANSLATED


ROSETTA_HINT = ("HDDCAT กำลังรันใต้ Rosetta เลยสั่งเปิด Finder ไม่ได้ — ปิดก่อน: "
                "คลิกขวา HDDCAT.app ใน Applications > Get Info แล้วเอาติ๊ก "
                '"Open using Rosetta" ออก จากนั้นเปิดแอปใหม่')


def _reap_later(proc, seconds=30):
    """Wait on a fire-and-forget child off the caller's thread, so it can't sit
    around as a zombie - and give up if it never finishes."""
    def wait():
        try:
            proc.wait(timeout=seconds)
        except Exception:
            pass
    threading.Thread(target=wait, daemon=True).start()


def reveal_in_file_manager(target):
    """Show `target` in the desktop file manager: a folder opens, a file opens
    its folder with the file selected. Returns the command that was started.

    Deliberately does NOT wait for it. Launched from inside HDDCAT.app, `open`
    can sit in LaunchServices indefinitely without returning; waiting on that
    hangs the HTTP request forever and leaks a stuck child on every click. The
    path was already checked before we get here, so there is no exit status
    worth blocking a request for."""
    is_file = os.path.isfile(target)
    if sys.platform == "darwin":
        cmd = ["open", "-R", target] if is_file else ["open", target]
    elif os.name == "nt":
        cmd = ["explorer", f"/select,{target}"] if is_file else ["explorer", target]
    else:
        cmd = ["xdg-open", os.path.dirname(target) if is_file else target]
    _reap_later(subprocess.Popen(cmd, stdout=subprocess.DEVNULL,
                                 stderr=subprocess.DEVNULL, start_new_session=True))
    return cmd


def cmd_report(args):
    conn = get_conn(args.db)
    overview = drives_overview(conn)
    if not overview:
        print("ยังไม่มี drive ไหนถูก scan")
        return
    for d in overview:
        label, total_bytes, free_bytes, last_scanned = (
            d["label"], d["total_bytes"], d["free_bytes"], d["last_scanned"])
        n, s = d["files"], d["bytes"]
        scanned_date = time.strftime("%Y-%m-%d %H:%M", time.localtime(last_scanned))
        print(f"\n=== {label} ===")
        print(f"scanned: {scanned_date}")
        print(f"cataloged: {n} files, {human_size(s)}")
        if total_bytes:
            print(f"disk: {human_size(total_bytes)} total, {human_size(free_bytes)} free "
                  f"({free_bytes/total_bytes*100:.0f}%)")
        top_ext = conn.execute(
            "SELECT ext, COUNT(*) c, SUM(size) s FROM files WHERE drive_label=? "
            "GROUP BY ext ORDER BY s DESC LIMIT 5",
            (label,)
        ).fetchall()
        for ext, c, s in top_ext:
            print(f"  {ext or '(no ext)'}: {c} files, {human_size(s)}")


def normalize_name(name):
    name = name.lower()
    name = re.sub(r'[_\-\s]+', ' ', name)
    name = re.sub(r'[^\w\s]', '', name)
    name = re.sub(r'\b(20\d{2}|19\d{2})\b', '', name)  # strip year numbers
    name = re.sub(r'\s+', ' ', name).strip()
    return name


_MONTH = r'(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)'
_DATE_PATTERNS = [
    re.compile(r'\d{4}[.\-/]\d{1,2}[.\-/]\d{1,2}', re.I),  # 2025.09.11 / 2026-03-10
    re.compile(r'\d{4}[.\-/]\d{1,2}', re.I),                # 2026-04
    re.compile(r'\d{1,2}[.\-/]\d{1,2}[.\-/]\d{2,4}', re.I), # 25.10.12
    re.compile(r'\d{1,2}[.\-/]\d{1,2}', re.I),              # 12-07
    re.compile(r'\d{1,2}\s*' + _MONTH + r'\w*', re.I),      # 25Feb, 25 Feb
    re.compile(_MONTH + r'\w*\s*\d{1,2}', re.I),            # Feb25
    re.compile(r'\b(19|20)\d{2}\b'),                        # bare 4-digit year
]
_STOPWORDS = {"at", "for", "the", "of", "a", "an", "and", "in", "on", "to", "with"}


def client_tokens(name):
    """Strip date/month fragments, then return significant word tokens (client-name candidates)."""
    for pat in _DATE_PATTERNS:
        name = pat.sub(' ', name)
    name = name.lower()
    raw = re.findall(r'[^\W_]+', name, re.UNICODE)
    return set(t for t in raw if len(t) >= 3 and t not in _STOPWORDS and not t.isdigit())


def cmd_groups(args):
    conn = get_conn(args.db)
    rows = conn.execute(
        "SELECT drive_label, depth1, COUNT(*), SUM(size) FROM files "
        "WHERE depth1 != '' GROUP BY drive_label, depth1"
    ).fetchall()
    if not rows:
        print("ไม่มีข้อมูลพอจะจัดกลุ่ม (scan อย่างน้อย 2 drive ก่อน)")
        return

    if args.by_client:
        cmd_groups_by_client(args, rows)
        return

    items = [{"drive": d, "name": name, "norm": normalize_name(name), "count": c, "size": s}
             for d, name, c, s in rows]
    n = len(items)
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    for i in range(n):
        for j in range(i + 1, n):
            if items[i]["drive"] == items[j]["drive"]:
                continue  # only cluster across DIFFERENT drives
            a, b = items[i]["norm"], items[j]["norm"]
            if not a or not b:
                continue
            ratio = difflib.SequenceMatcher(None, a, b).ratio()
            ac, bc = a.replace(" ", ""), b.replace(" ", "")  # catch "NKMedic" vs "NK Medic Group"
            if ratio >= args.threshold or a in b or b in a or ac in bc or bc in ac:
                union(i, j)

    clusters = defaultdict(list)
    for i in range(n):
        clusters[find(i)].append(items[i])

    results = []
    for members in clusters.values():
        drives_involved = set(m["drive"] for m in members)
        if len(drives_involved) < args.min_drives:
            continue
        total_size = sum(m["size"] for m in members)
        results.append((total_size, members))
    results.sort(key=lambda x: -x[0])

    if not results:
        print(f"ไม่เจอกลุ่มที่ folder ชื่อคล้ายกันอยู่คนละ drive ({args.min_drives}+ drives) "
              f"ที่ threshold {args.threshold}")
        print("ลองลด --threshold ลง (เช่น 0.6) ถ้าคิดว่าควรเจอมากกว่านี้")
        return

    print(f"เจอ {len(results)} กลุ่มที่กระจายอยู่คนละ drive:\n")
    for total_size, members in results:
        names = sorted(set(m["name"] for m in members))
        label = " / ".join(names[:3]) + (" ..." if len(names) > 3 else "")
        print(f"--- {label}  (รวม {human_size(total_size)}) ---")
        members_sorted = sorted(members, key=lambda m: -m["size"])
        for m in members_sorted:
            print(f"  [{m['drive']}] {m['name']}  -  {m['count']} files, {human_size(m['size'])}")
        target = members_sorted[0]["drive"]
        others = sorted(set(m["drive"] for m in members_sorted) - {target})
        print(f"  แนะนำ: รวมเข้า [{target}] (มีของกลุ่มนี้เยอะสุดอยู่แล้ว) ย้ายจาก {', '.join(others)}")
        print()


def cmd_groups_by_client(args, rows):
    items = [{"drive": d, "name": name, "tokens": client_tokens(name), "count": c, "size": s}
             for d, name, c, s in rows]
    n = len(items)
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    token_index = defaultdict(list)
    for i, it in enumerate(items):
        for tok in it["tokens"]:
            token_index[tok].append(i)

    # ignore tokens that show up across too many different folders - those are
    # generic words (e.g. "final", "video", "event"), not client names
    for tok, idxs in token_index.items():
        if len(set(idxs)) > args.max_token_spread:
            continue
        for k in range(1, len(idxs)):
            union(idxs[0], idxs[k])

    clusters = defaultdict(list)
    for i in range(n):
        clusters[find(i)].append(items[i])

    results = []
    for members in clusters.values():
        if len(members) < args.min_jobs:
            continue
        total_size = sum(m["size"] for m in members)
        results.append((total_size, members))
    results.sort(key=lambda x: -x[0])

    if not results:
        print(f"ไม่เจอกลุ่มลูกค้าที่มีงานซ้ำ {args.min_jobs}+ งานขึ้นไป "
              f"(ตัด date/เดือนออกแล้ว เทียบ token ที่เหลือ)")
        print("ลอง --min-jobs 2 หรือเช็คว่าชื่อ folder มี pattern วันที่ที่ script ยังไม่รู้จักไหม")
        return

    print(f"เจอ {len(results)} กลุ่มลูกค้า/บริษัท (รวมทุก drive, ตัด ปี/เดือน/วันที่ ออกจากชื่อแล้ว):\n")
    for total_size, members in results:
        names = sorted(set(m["name"] for m in members))
        drives_involved = sorted(set(m["drive"] for m in members))
        print(f"--- {' | '.join(names)}  (รวม {human_size(total_size)}, "
              f"{len(members)} งาน, drive: {', '.join(drives_involved)}) ---")
        for m in sorted(members, key=lambda m: -m["size"]):
            print(f"  [{m['drive']}] {m['name']}  -  {m['count']} files, {human_size(m['size'])}")
        print()


_YEAR_ONLY = re.compile(r'^(19|20)\d{2}$')
# leading date at start of a folder name: 22-07-07, 2025.09.11, 2026-04, 12-07
_LEADING_DATE = re.compile(r'^(\d{2,4})[-._](\d{1,2})(?:[-._](\d{1,2}))?')


def leading_date(name):
    """Return the raw leading date string of a folder name, or None. Does NOT convert
    CE/BE - the 2-digit prefix is kept as-is because it's ambiguous."""
    m = _LEADING_DATE.match(name.strip())
    return m.group(0) if m else None


def normalize_date(name, ref_year=None):
    """Parse the leading date and return a normalized CE 'YYYY-MM-DD' (or 'YYYY-MM'),
    plus a sort tuple. Rules:
      - 4-digit 2400-2600 -> BE, convert to CE (-543)
      - 4-digit other     -> CE as-is
      - 2-digit YY (ambiguous) -> compute both CE(20YY) and BE-short(1957+YY),
        pick whichever CE year is closest to ref_year (the folder's file mtime year).
        Falls back to CE 20YY when ref_year is unknown.
    Returns (display_str, sort_tuple, cal) where cal is 'CE'/'BE'/'' for transparency.
    """
    m = _LEADING_DATE.match(name.strip())
    if not m:
        return "", None, ""
    y, mo, da = m.group(1), m.group(2), m.group(3)
    raw = int(y)
    cal = ""
    if len(y) <= 2:
        ce_year = 2000 + raw          # e.g. 22 -> 2022
        be_year = 1957 + raw          # 25YY -> CE : (2500+YY)-543 = 1957+YY, e.g. 65 -> 2022
        this_year = time.localtime().tm_year
        if ce_year > this_year + 1:
            # CE reading would be an implausible future (e.g. 67 -> 2067) -> must be BE short
            yi, cal = be_year, "BE"
        elif ref_year:
            yi = ce_year if abs(ce_year - ref_year) <= abs(be_year - ref_year) else be_year
            cal = "CE" if yi == ce_year else "BE"
        else:
            yi, cal = ce_year, "CE"
    elif 2400 <= raw <= 2600:
        yi, cal = raw - 543, "BE"
    else:
        yi, cal = raw, "CE"
    mi = int(mo)
    di = int(da) if da else 0
    disp = f"{yi:04d}-{mi:02d}-{di:02d}" if di else f"{yi:04d}-{mi:02d}"
    return disp, (yi, mi, di), cal


NO_CLIENT = "(no client)"


def build_smart_folders(rows):
    """Smart-depth aggregation (shared by export-folders-csv and the web Library view).
    Takes raw (drive_label, relpath, size, mtime) rows, returns unsorted list of dicts
    with drive/type/client/job/date/dnorm/dsort/cal/myear/count/size keys."""
    # Pass 1: for each (drive, top-folder) find whether it wraps date-prefixed jobs
    top_children = defaultdict(set)   # (drive, d1) -> set of immediate child folder names
    for drive_label, relpath, size, mtime in rows:
        parts = relpath.split(os.sep)
        if len(parts) > 2:
            top_children[(drive_label, parts[0])].add(parts[1])
    is_wrapper = {}
    for key, kids in top_children.items():
        drive_label, d1 = key
        if leading_date(d1):
            is_wrapper[key] = False       # d1 is itself a dated job
        else:
            is_wrapper[key] = any(leading_date(k) for k in kids)

    # Pass 2: assign each file to a (folder, type) bucket
    # bucket -> [count, size, min_mt, max_mt]
    agg = defaultdict(lambda: [0, 0, None, None])
    for drive_label, relpath, size, mtime in rows:
        parts = relpath.split(os.sep)
        if len(parts) == 1:
            folder, typ = "(root)", "other"
        else:
            d1 = parts[0]
            key1 = (drive_label, d1)
            if leading_date(d1):
                folder, typ = d1, "job"
            elif is_wrapper.get(key1):
                if len(parts) > 2:
                    child = parts[1]
                    folder = d1 + os.sep + child
                    typ = "job" if leading_date(child) else "asset"
                else:
                    folder = d1 + os.sep + "(loose files)"
                    typ = "asset"
            else:
                folder, typ = d1, "other"
        rec = agg[(drive_label, folder, typ)]
        rec[0] += 1
        rec[1] += size
        rec[2] = mtime if rec[2] is None else min(rec[2], mtime)
        rec[3] = mtime if rec[3] is None else max(rec[3], mtime)

    # build output rows with client/job split
    out = []
    for (drive_label, folder, typ), (cnt, size, min_mt, max_mt) in agg.items():
        fparts = folder.split(os.sep)
        if len(fparts) >= 2:
            client = fparts[0]
            job = os.sep.join(fparts[1:])
        else:
            client = NO_CLIENT
            job = folder
        dname = leading_date(job) or ""
        ref_year = int(time.strftime("%Y", time.localtime(min_mt))) if min_mt else None
        dnorm, dsort, cal = normalize_date(job, ref_year)
        yo = time.strftime("%Y", time.localtime(min_mt)) if min_mt else ""
        yn = time.strftime("%Y", time.localtime(max_mt)) if max_mt else ""
        myear = yo if yo == yn else f"{yo}-{yn}"
        out.append({
            "drive": drive_label, "type": typ, "client": client, "job": job,
            "date": dname, "dnorm": dnorm, "dsort": dsort, "cal": cal,
            "myear": myear, "count": cnt, "size": size,
            "folder": folder,
        })
    return out


def sort_folders(out, sort="client"):
    """Shared sort for smart-depth rows: 'client' = client then date (default), 'size' = largest first."""
    def date_key(d):
        # normalized CE date sorts chronologically within a client;
        # no-date rows (assets) sort last within their client block
        return (0, d["dsort"]) if d["dsort"] else (1, (0, 0, 0))

    if sort == "size":
        out.sort(key=lambda d: -d["size"])
    else:  # client -> date (default)
        out.sort(key=lambda d: (d["client"] == NO_CLIENT, d["client"].lower(),
                                date_key(d), -d["size"]))
    return out


def cmd_export_folders_csv(args):
    import csv
    conn = get_conn(args.db)
    rows = conn.execute("SELECT drive_label, relpath, size, mtime FROM files").fetchall()
    if not rows:
        print("ยังไม่มีข้อมูล (scan ก่อน)")
        return
    depth = args.depth
    smart = args.smart_depth

    if not smart:
        # ---- fixed-depth mode (unchanged) ----
        agg = defaultdict(lambda: [0, 0, None, None])
        for drive_label, relpath, size, mtime in rows:
            parts = relpath.split(os.sep)
            if len(parts) > depth:
                folder = os.sep.join(parts[:depth])
            elif len(parts) > 1:
                folder = os.sep.join(parts[:-1])
            else:
                folder = "(root)"
            rec = agg[(drive_label, folder)]
            rec[0] += 1
            rec[1] += size
            rec[2] = mtime if rec[2] is None else min(rec[2], mtime)
            rec[3] = mtime if rec[3] is None else max(rec[3], mtime)
        items = sorted(agg.items(), key=lambda kv: -kv[1][1])
        with open(args.output, "w", newline="", encoding="utf-8-sig") as f:
            w = csv.writer(f)
            w.writerow(["drive_label", "folder", "mtime_year", "file_count", "size_human"])
            for (drive_label, folder), (cnt, size, min_mt, max_mt) in items:
                yo = time.strftime("%Y", time.localtime(min_mt)) if min_mt else ""
                yn = time.strftime("%Y", time.localtime(max_mt)) if max_mt else ""
                year = yo if yo == yn else f"{yo}-{yn}"
                w.writerow([drive_label, folder, year, cnt, human_size(size)])
        print(f"wrote {len(items)} folder groups (depth={depth}) to {args.output}, sorted by size desc")
        print("คอลัมน์ mtime_year = ปีจากวันที่แก้ไขไฟล์ (อาจเพี้ยนถ้าเคย copy ข้าม drive)")
        return

    # ---- smart-depth mode ----  (logic lives in build_smart_folders/sort_folders,
    # shared with the web UI Library view)
    out = sort_folders(build_smart_folders(rows), args.sort)

    njob = sum(1 for d in out if d["type"] == "job")
    with open(args.output, "w", newline="", encoding="utf-8-sig") as f:
        w = csv.writer(f)
        w.writerow(["drive_label", "type", "client", "job", "date_norm", "cal",
                    "date_in_name", "mtime_year", "file_count", "size_human"])
        for d in out:
            w.writerow([d["drive"], d["type"], d["client"], d["job"], d["dnorm"], d["cal"],
                        d["date"], d["myear"], d["count"], human_size(d["size"])])
    sort_desc = "client แล้ววันที่" if args.sort == "client" else "ขนาดใหญ่->เล็ก"
    print(f"wrote {len(out)} rows (smart-depth) to {args.output}, เรียงตาม {sort_desc}")
    print(f"  จับเป็นงาน (type=job) {njob} งาน - folder ที่ชื่อขึ้นต้นด้วยวันที่")
    print("  type=asset = โฟลเดอร์ใช้ร่วม (Music Library ฯลฯ), type=other = อื่นๆ")
    print("  client/job แยกคอลัมน์แล้ว - ใน Excel group ตาม client ได้เลย, filter type=job ดูเฉพาะงาน")
    print("  date_norm = ค.ศ. YYYY-MM-DD; cal = ระบบเดาว่าชื่อเดิมเป็น ค.ศ.(CE)/พ.ศ.(BE) โดยดู mtime ช่วย")
    print("  ถ้า cal เดาผิด ให้ดู date_in_name (ดิบ) เทียบ - เลข 2 หลักที่ mtime เพี้ยนมากอาจตัดสินผิด")


def cmd_export_csv(args):
    import csv
    conn = get_conn(args.db)
    rows = conn.execute(
        "SELECT drive_label, relpath, filename, ext, size, mtime, depth1 "
        "FROM files ORDER BY drive_label, relpath"
    ).fetchall()
    if not rows:
        print("ยังไม่มีข้อมูล (scan ก่อน)")
        return
    with open(args.output, "w", newline="", encoding="utf-8-sig") as f:
        w = csv.writer(f)
        w.writerow(["drive_label", "path", "filename", "ext",
                    "size_human", "modified", "top_folder"])
        for drive_label, relpath, filename, ext, size, mtime, depth1 in rows:
            mdate = time.strftime("%Y-%m-%d", time.localtime(mtime))
            w.writerow([drive_label, relpath, filename, ext,
                        human_size(size), mdate, depth1])
    print(f"wrote {len(rows)} rows to {args.output}")
    print("เปิดด้วย Excel/Numbers แล้วกด Cmd+A > Insert Table (หรือ Format as Table) เพื่อเปิด sort/filter")


def forget_drive(conn, label):
    """Remove one drive's rows from the catalog (files + drives). Touches ONLY the
    catalog database - never the real files on any disk."""
    n = conn.execute("SELECT COUNT(*) FROM files WHERE drive_label=?", (label,)).fetchone()[0]
    known = conn.execute("SELECT COUNT(*) FROM drives WHERE drive_label=?", (label,)).fetchone()[0]
    if n == 0 and known == 0:
        return None
    conn.execute("DELETE FROM files WHERE drive_label=?", (label,))
    conn.execute("DELETE FROM drives WHERE drive_label=?", (label,))
    conn.execute("DELETE FROM drive_paths WHERE drive_label=?", (label,))
    conn.commit()
    return n


def build_dedup(conn, min_size=1_048_576, max_groups=500):
    """Duplicate-file candidates from catalog data only: same filename + same exact size.
    Read-only with respect to the actual files - drives don't even need to be plugged in
    (we can't hash contents for the same reason). Returns (groups, total_waste, group_count);
    groups capped at max_groups, sorted by reclaimable space desc."""
    # one-time index so the self-join is fast on ~1M rows (adds no data, changes no logic)
    conn.execute("CREATE INDEX IF NOT EXISTS idx_files_name_size ON files(filename, size)")
    conn.commit()
    rows = conn.execute(
        """SELECT f.filename, f.size, f.drive_label, f.relpath, f.mtime
           FROM files f JOIN (
               SELECT filename, size FROM files
               WHERE size >= ? GROUP BY filename, size HAVING COUNT(*) > 1
           ) d ON f.filename = d.filename AND f.size = d.size
           ORDER BY f.size DESC, f.filename, f.drive_label, f.relpath""",
        (min_size,)).fetchall()
    by_key = {}
    for filename, size, drive, relpath, mtime in rows:
        by_key.setdefault((filename, size), []).append(
            {"drive": drive, "relpath": relpath,
             "mdate": time.strftime("%Y-%m-%d", time.localtime(mtime))})
    groups = []
    total_waste = 0
    for (filename, size), members in by_key.items():
        waste = size * (len(members) - 1)
        total_waste += waste
        groups.append({"filename": filename, "size": size, "size_human": human_size(size),
                       "copies": len(members), "waste": waste,
                       "waste_human": human_size(waste), "members": members})
    groups.sort(key=lambda g: -g["waste"])
    return groups[:max_groups], total_waste, len(groups)


def cmd_dedup(args):
    conn = get_conn(args.db)
    min_size = int(args.min_size_mb * 1024 * 1024)
    groups, total_waste, ngroups = build_dedup(conn, min_size=min_size, max_groups=args.limit)
    if not groups:
        print(f"ไม่เจอไฟล์ซ้ำ (เทียบชื่อไฟล์+ขนาดตรงกัน, ขนาด >= {args.min_size_mb}MB)")
        return
    print(f"เจอ {ngroups} กลุ่มไฟล์ซ้ำ (เทียบจากชื่อไฟล์+ขนาดตรงกัน - ไม่ได้อ่านเนื้อไฟล์ "
          f"เพราะ drive อาจไม่ได้เสียบอยู่)")
    print(f"พื้นที่ที่คืนได้ถ้าเก็บไว้ชุดเดียว: ~{human_size(total_waste)}\n")
    for g in groups:
        print(f"--- {g['filename']}  ({g['size_human']} x {g['copies']} ชุด, "
              f"คืนได้ {g['waste_human']}) ---")
        for m in g["members"]:
            print(f"  [{m['drive']}] {m['relpath']}")
        print()
    if ngroups > len(groups):
        print(f"(แสดง {len(groups)} กลุ่มแรกจาก {ngroups} กลุ่ม - เรียงตามพื้นที่ที่คืนได้)")


# =============================== reclaim space ===============================
# "อะไรลบ/ย้ายได้บ้าง" - answered from catalog metadata only: no drive needs to be
# plugged in, no file is ever read, and nothing here deletes anything. Every code
# path below is read-only by construction; the UI hands the user a list.

# Anything outside this window is a broken timestamp, not an old file. Real
# catalogs contain files dated 2262 and 1904 (copies, bad cameras, filesystem
# quirks) - scoring by age without this guard puts garbage at the top.
MTIME_FLOOR = 946684800.0          # 2000-01-01
YEAR_SECONDS = 365 * 86400

# Junk rules. `where` is a fixed SQL fragment (never user input). tier "safe" =
# the app that made it can regenerate it; tier "review" = looks like junk but
# losing it costs something (Auto-Save is a project backup, a proxy may still be
# linked in an open timeline).
# NOTE: .DS_Store / Thumbs.db / desktop.ini can never show up here - SKIP_FILES
# drops them at scan time, so the catalog has no record of them at all.
RECLAIM_RULES = [
    {"id": "premiere_previews", "tier": "safe",
     "label": "Premiere Video/Audio Previews",
     "note": "ไฟล์พรีวิวที่ Premiere สร้างใหม่ได้เอง",
     "where": "relpath LIKE '%Adobe Premiere Pro Video Previews%' "
              "OR relpath LIKE '%Adobe Premiere Pro Audio Previews%'"},
    {"id": "premiere_cache", "tier": "safe",
     "label": "Premiere peak/conform (.pek/.cfa)",
     "note": "ไฟล์ waveform/conform สร้างใหม่อัตโนมัติเมื่อเปิดงาน",
     "where": "ext IN ('.pek', '.cfa')"},
    {"id": "lightroom_previews", "tier": "safe",
     "label": "Lightroom previews",
     "note": "พรีวิวของ Lightroom สร้างใหม่ได้จากไฟล์ต้นฉบับ",
     "where": "ext = '.lrprev' OR relpath LIKE '%Previews.lrdata%'"},
    {"id": "resolve_cache", "tier": "safe",
     "label": "DaVinci Resolve cache / ProxyMedia",
     "note": "cache ที่ Resolve สร้างใหม่ได้",
     "where": "relpath LIKE '%CacheClip%' OR relpath LIKE '%ProxyMedia%'"},
    {"id": "fcp_render", "tier": "safe",
     "label": "Final Cut render / transcoded media",
     "note": "ไฟล์ render ของ Final Cut สร้างใหม่ได้",
     "where": "relpath LIKE '%Render Files%' OR relpath LIKE '%Transcoded Media%'"},
    {"id": "appledouble", "tier": "safe",
     "label": "AppleDouble (ไฟล์ ._)",
     "note": "เศษ metadata ที่ macOS ทิ้งไว้บนไดรฟ์ exFAT/FAT",
     "where": "filename LIKE '._%'"},
    {"id": "temp", "tier": "safe",
     "label": "ไฟล์ชั่วคราว (.tmp/.temp/.bak)",
     "note": "ของค้างจากโปรแกรมที่ปิดไม่สมบูรณ์",
     "where": "ext IN ('.tmp', '.temp', '.bak')"},
    {"id": "premiere_autosave", "tier": "review",
     "label": "Premiere Auto-Save",
     "note": "เป็นไฟล์โปรเจกต์สำรอง - ลบแล้วกู้งานย้อนหลังไม่ได้ ดูก่อนลบ",
     "where": "relpath LIKE '%Auto-Save%'"},
    {"id": "proxy", "tier": "review",
     "label": "โฟลเดอร์ proxy",
     "note": "ถ้ายังตัดงานนั้นอยู่ proxy อาจถูกลิงก์ในไทม์ไลน์ ดูก่อนลบ",
     "where": "relpath LIKE '%/Proxy/%' OR relpath LIKE '%/Proxies/%' "
              "OR relpath LIKE 'Proxy/%' OR relpath LIKE 'Proxies/%'"},
]
_RULES_BY_ID = {r["id"]: r for r in RECLAIM_RULES}

# ext -> bucket for the "พื้นที่หายไปไหน" rollup. Anything unlisted lands in "อื่นๆ".
RECLAIM_TYPES = [
    ("วิดีโอ", ['.mp4', '.mov', '.r3d', '.braw', '.mxf', '.avi', '.mts', '.m2ts',
                '.m4v', '.insv', '.mkv', '.wmv', '.lrf']),
    ("ภาพ RAW", ['.cr3', '.cr2', '.nef', '.dng', '.arw', '.raf', '.orf', '.rw2', '.srw']),
    ("ภาพ", ['.jpg', '.jpeg', '.png', '.heic', '.tif', '.tiff', '.webp', '.psd',
             '.psb', '.gif']),
    ("เสียง", ['.wav', '.mp3', '.aif', '.aiff', '.m4a', '.flac', '.aac']),
    ("ไฟล์งาน/โปรเจกต์", ['.prproj', '.aep', '.drp', '.skp', '.dwg', '.indd', '.ai',
                          '.fcpxml', '.edl', '.aaf']),
    ("บีบอัด/อิมเมจ", ['.zip', '.rar', '.7z', '.dmg', '.iso', '.tar', '.gz']),
    ("เอกสาร", ['.pdf', '.doc', '.docx', '.xls', '.xlsx', '.ppt', '.pptx', '.txt', '.csv']),
    ("cache/ชั่วคราว", ['.pek', '.cfa', '.lrprev', '.tmp', '.temp', '.bak', '.thm']),
]

_RECLAIM_CACHE = {}
_RECLAIM_CACHE_LOCK = threading.Lock()


def _reclaim_cache_key(conn):
    """Anything that changes the answer (a scan, a forget) moves last_scanned or
    the drive count, so this is enough to invalidate by itself."""
    row = conn.execute(
        "SELECT COALESCE(MAX(last_scanned), 0), COUNT(*) FROM drives").fetchone()
    return "%s:%s" % (row[0], row[1])


def _cached(conn, name, build):
    key = _reclaim_cache_key(conn) + "|" + name
    with _RECLAIM_CACHE_LOCK:
        if key in _RECLAIM_CACHE:
            return _RECLAIM_CACHE[key]
    value = build()
    with _RECLAIM_CACHE_LOCK:
        for stale in [k for k in _RECLAIM_CACHE if not k.startswith(key.split("|")[0])]:
            del _RECLAIM_CACHE[stale]     # drop everything from an older catalog state
        _RECLAIM_CACHE[key] = value
    return value


def smart_folders_cached(conn):
    """The smart library, memoised.

    build_smart_folders reads every row in `files` and regroups them in Python.
    On a 40-drive catalog that is seconds of work and a few hundred MB of rows,
    and it ran on every page load, after every scan, after every drive removal
    and on every MCP call. The answer only changes when the catalog changes,
    which is exactly what _reclaim_cache_key already tracks.

    Returns the unsorted rows; callers sort a copy, because sort_folders sorts
    in place and would otherwise reorder the cached list under everyone else.
    """
    def build():
        rows = conn.execute(
            "SELECT drive_label, relpath, size, mtime FROM files").fetchall()
        out = build_smart_folders(rows)
        for d in out:
            d["size_human"] = human_size(d["size"])
        return out

    return _cached(conn, "smart_folders", build)


def _safe_date(mtime):
    """Formatted date, or None when the timestamp is impossible (see MTIME_FLOOR)."""
    if mtime is None or mtime < MTIME_FLOOR or mtime > time.time() + 86400:
        return None
    return time.strftime("%Y-%m-%d", time.localtime(mtime))


def reclaim_junk_summary(conn):
    """Per-rule file count + bytes. Measured on a 2M-row catalog: running the
    rules one at a time takes ~3.7s, folding them into a single pass with CASE
    WHEN takes ~5.7s - some rules ride the filename index, and one pass forces
    every predicate onto every row. So: one query per rule, and cache it."""
    def build():
        out = []
        for rule in RECLAIM_RULES:
            n, b = conn.execute(
                "SELECT COUNT(*), COALESCE(SUM(size), 0) FROM files WHERE " + rule["where"]
            ).fetchone()
            out.append({"id": rule["id"], "label": rule["label"], "tier": rule["tier"],
                        "note": rule["note"], "files": n, "bytes": b,
                        "bytes_human": human_size(b)})
        return out
    return _cached(conn, "junk", build)


def reclaim_junk_files(conn, rule_id, limit=500):
    rule = _RULES_BY_ID.get(rule_id)
    if rule is None:
        return None
    rows = conn.execute(
        "SELECT drive_label, relpath, size, mtime FROM files WHERE " + rule["where"] +
        " ORDER BY size DESC LIMIT ?", (limit,)).fetchall()
    return [{"drive": d, "path": p, "files": 1, "size": s,
             "size_human": human_size(s), "mdate": _safe_date(mt)}
            for d, p, s, mt in rows]


def reclaim_bigold(conn, min_bytes, years, drive=None, mode="file", limit=200):
    """Big files (or job folders) nobody has touched in a long time, ranked by how
    much space deleting them would actually return. Files with a broken mtime are
    excluded and reported separately - see reclaim_bad_mtime()."""
    now = time.time()
    cutoff = now - years * YEAR_SECONDS
    where_drive = " AND drive_label = ?" if drive else ""

    if mode == "folder":
        args = [MTIME_FLOOR, now + 86400, cutoff]
        if drive:
            args.append(drive)
        rows = conn.execute(
            "SELECT drive_label, depth1, COUNT(*), SUM(size), MAX(mtime) FROM files "
            "WHERE mtime BETWEEN ? AND ? AND mtime < ?" + where_drive +
            " GROUP BY drive_label, depth1 HAVING SUM(size) >= ? "
            "ORDER BY SUM(size) DESC LIMIT ?", args + [min_bytes, limit]).fetchall()
        return [{"drive": d, "path": f or "(root)", "files": n, "size": b,
                 "size_human": human_size(b), "mdate": _safe_date(newest),
                 "years": round((now - newest) / YEAR_SECONDS, 1)}
                for d, f, n, b, newest in rows]

    args = [MTIME_FLOOR, now + 86400, cutoff, min_bytes]
    if drive:
        args.append(drive)
    args += [now, float(YEAR_SECONDS), limit]
    rows = conn.execute(
        "SELECT drive_label, relpath, size, mtime FROM files "
        "WHERE mtime BETWEEN ? AND ? AND mtime < ? AND size >= ?" + where_drive +
        " ORDER BY size * (1.0 + (? - mtime) / ?) DESC LIMIT ?", args).fetchall()
    return [{"drive": d, "path": p, "files": 1, "size": s, "size_human": human_size(s),
             "mdate": _safe_date(mt), "years": round((now - mt) / YEAR_SECONDS, 1)}
            for d, p, s, mt in rows]


def reclaim_bigold_total(conn, min_bytes, years, drive=None, mode="file"):
    """Everything matching the filter, not just the page being displayed - the
    headline number has to be the real total or it quietly understates the win."""
    now = time.time()
    args = [MTIME_FLOOR, now + 86400, now - years * YEAR_SECONDS]
    where_drive = " AND drive_label = ?" if drive else ""
    if mode == "folder":
        if drive:
            args.append(drive)
        n, b = conn.execute(
            "SELECT COUNT(*), COALESCE(SUM(b), 0) FROM (SELECT SUM(size) b FROM files "
            "WHERE mtime BETWEEN ? AND ? AND mtime < ?" + where_drive +
            " GROUP BY drive_label, depth1 HAVING SUM(size) >= ?)",
            args + [min_bytes]).fetchone()
    else:
        args.append(min_bytes)
        if drive:
            args.append(drive)
        n, b = conn.execute(
            "SELECT COUNT(*), COALESCE(SUM(size), 0) FROM files "
            "WHERE mtime BETWEEN ? AND ? AND mtime < ? AND size >= ?" + where_drive,
            args).fetchone()
    return {"items": n, "bytes": b, "bytes_human": human_size(b)}


def reclaim_mark_duplicates(conn, rows):
    """Flag rows that have a same-name same-size copy on another drive - those are
    the safest ones to delete first. Same caveat as the duplicates section: this
    compares filename + size, never contents, so it means 'almost certainly the
    same file', not 'proven identical'."""
    for r in rows:
        if r.get("files", 1) != 1:
            continue
        n = conn.execute(
            "SELECT COUNT(DISTINCT drive_label) FROM files WHERE filename = ? AND size = ?",
            (os.path.basename(r["path"]), r["size"])).fetchone()[0]
        r["copies_elsewhere"] = max(0, n - 1)
    return rows


def reclaim_by_type(conn):
    """Where the space actually went, per drive and overall."""
    def build():
        bucket_of = {}
        for label, exts in RECLAIM_TYPES:
            for e in exts:
                bucket_of[e] = label
        per_drive, totals = {}, {}
        for drive, ext, n, b in conn.execute(
                "SELECT drive_label, ext, COUNT(*), SUM(size) FROM files "
                "GROUP BY drive_label, ext"):
            label = bucket_of.get((ext or "").lower(), "อื่นๆ")
            cur = per_drive.setdefault(drive, {}).setdefault(label, [0, 0])
            cur[0] += n
            cur[1] += b or 0
            t = totals.setdefault(label, [0, 0])
            t[0] += n
            t[1] += b or 0

        def pack(d):
            out = [{"label": k, "files": v[0], "bytes": v[1], "bytes_human": human_size(v[1])}
                   for k, v in d.items()]
            out.sort(key=lambda x: -x["bytes"])
            return out

        return {"total": pack(totals), "drives": {k: pack(v) for k, v in per_drive.items()}}
    return _cached(conn, "bytype", build)


def reclaim_bad_mtime(conn):
    """Files whose timestamp is impossible - they can't be judged by age, so they
    get their own bucket instead of silently skewing the rankings."""
    def build():
        n, b = conn.execute(
            "SELECT COUNT(*), COALESCE(SUM(size), 0) FROM files WHERE mtime < ? OR mtime > ?",
            (MTIME_FLOOR, time.time() + 86400)).fetchone()
        return {"files": n, "bytes": b, "bytes_human": human_size(b)}
    return _cached(conn, "badmtime", build)


# ------------------------------ move plan (Phase 3) ------------------------------
# "ไดรฟ์ไหนใกล้เต็ม ย้ายอะไรไปไหนดี" - ยังคงเป็นการอ่านอย่างเดียว: เสนอเป็น checklist
# ไม่มีการย้าย/ลบไฟล์ใด ๆ จากโค้ดนี้

RECLAIM_TARGET_FREE = 0.15         # อยากให้ทุกไดรฟ์เหลือที่ว่างอย่างน้อยเท่านี้
_SAME_VOLUME_SLACK = 2 * 1024 ** 3  # free ต่างกันไม่เกินเท่านี้ + ความจุเท่ากัน = ไดรฟ์ลูกเดียวกัน


def reclaim_volume_groups(conn):
    """หลาย label อาจเป็นดิสก์ลูกเดียวกัน (เช่น Mac-Desktop / Mac-Documents / Mac-Pictures
    ที่เป็น SSD ในเครื่องลูกเดียว) - ถ้าไม่จับกลุ่มไว้ ที่ว่างก้อนเดียวจะถูกนับซ้ำเป็นหลาย
    ปลายทาง และแผนจะเสนอ "ย้ายจากตัวเองไปตัวเอง". เกณฑ์: ความจุเท่ากันเป๊ะ และที่ว่างต่างกัน
    ไม่เกิน 2GB (ตรวจกับข้อมูลจริงแล้ว: แยก Mac-* ห้า label ออกจากไดรฟ์ 2TB ห้าลูกที่ความจุ
    เท่ากันแต่ที่ว่างต่างกันหลายร้อย GB ได้ถูกต้อง)"""
    rows = conn.execute(
        "SELECT drive_label, total_bytes, free_bytes, last_scanned FROM drives "
        "WHERE total_bytes IS NOT NULL AND free_bytes IS NOT NULL").fetchall()
    groups = []
    for label, total, free, scanned in rows:
        for g in groups:
            if g["total"] == total and abs(g["free"] - free) <= _SAME_VOLUME_SLACK:
                g["labels"].append(label)
                g["free"] = min(g["free"], free)
                g["scanned"] = min(g["scanned"] or 0, scanned or 0) or g["scanned"]
                break
        else:
            groups.append({"labels": [label], "total": total, "free": free,
                           "scanned": scanned})
    by_label = {}
    for i, g in enumerate(groups):
        g["id"] = i
        g["name"] = " + ".join(sorted(g["labels"]))
        for label in g["labels"]:
            by_label[label] = i
    return groups, by_label


RECLAIM_MIN_MOVE = 1073741824      # ต่ำกว่า 1GB ไม่คุ้มค่าที่จะสั่งให้คนไปลากย้าย


def reclaim_move_plan(conn, target_free=RECLAIM_TARGET_FREE, min_years=1.0,
                      max_moves_per_drive=6):
    """เสนอว่าไดรฟ์ที่ใกล้เต็มควรย้ายโฟลเดอร์ไหนไปไดรฟ์ไหน

    - คิดเป็น "ลูก" ไม่ใช่ "label": Mac-Desktop/Documents/Pictures/... คือ SSD ลูกเดียว
      ถ้าคิดแยกจะกลายเป็นขอที่ว่างซ้ำห้ารอบจากดิสก์ก้อนเดียวกัน
    - ผู้รับต้องไม่ใช่ลูกเดียวกับต้นทาง และรับแล้วตัวเองต้องยังเหลือ target_free
    - เลือกเฉพาะโฟลเดอร์ที่นิ่งแล้ว (ไฟล์ใหม่สุดเก่ากว่า min_years ปี) จะได้ไม่ไปยุ่งกับงานที่ยังทำอยู่
      และต้องใหญ่พอควรค่าแก่การย้าย (>= 1GB)
    - ถ้าไม่พอ บอกตรง ๆ ว่าขาดเท่าไหร่ **และเพราะอะไร** (ไม่มีของให้ย้าย vs ปลายทางเต็ม)
    """
    now = time.time()
    cutoff = now - min_years * YEAR_SECONDS
    groups, _by_label = reclaim_volume_groups(conn)

    # ที่ว่างที่แต่ละลูกยัง "แจกได้" โดยไม่ทำให้ตัวเองต่ำกว่าเป้า
    budget = {g["id"]: max(0, g["free"] - g["total"] * target_free) for g in groups}

    sources = [dict(g, need=g["total"] * target_free - g["free"],
                    pct=g["free"] / g["total"] * 100)
               for g in groups if g["free"] < g["total"] * target_free]
    sources.sort(key=lambda s: s["pct"])          # ลูกที่ตึงสุดได้เลือกก่อน

    plans = []
    for s in sources:
        placeholders = ",".join("?" * len(s["labels"]))
        # ขนาดต้องเป็นขนาด "ทั้งโฟลเดอร์" เพราะเวลาย้ายจริงมันย้ายไปทั้งก้อน - ถ้าไป SUM
        # เฉพาะไฟล์ที่ mtime ปกติ ตัวเลขจะต่ำกว่าจริง (เจอเคสต่างกัน ~5GB) แล้วปลายทางล้นได้
        # ส่วนการตัดสินว่า "เก่าแล้วหรือยัง" ใช้เฉพาะ mtime ที่เชื่อได้
        rows = conn.execute(
            "SELECT drive_label, depth1, COUNT(*), SUM(size), "
            "       MAX(CASE WHEN mtime BETWEEN ? AND ? THEN mtime END) AS newest "
            "FROM files WHERE drive_label IN (" + placeholders + ") AND depth1 <> '' "
            "GROUP BY drive_label, depth1 "
            "HAVING newest IS NOT NULL AND newest < ? AND SUM(size) >= ? "
            "ORDER BY SUM(size) DESC LIMIT 60",
            [MTIME_FLOOR, now + 86400] + list(s["labels"]) + [cutoff, RECLAIM_MIN_MOVE]
        ).fetchall()

        remaining = s["need"]
        moves = []
        blocked_by_space = False
        for label, folder, nfiles, size, newest in rows:
            if remaining <= 0 or len(moves) >= max_moves_per_drive:
                break
            # อย่าย้ายก้อนที่ใหญ่เกินความจำเป็นมาก - กินที่ปลายทางที่ไดรฟ์ลูกอื่นยังต้องใช้
            if size > remaining * 1.5 and any(
                    r[3] <= remaining * 1.5 for r in rows if r[3] >= RECLAIM_MIN_MOVE):
                continue
            dest = max((g for g in groups if g["id"] != s["id"]),
                       key=lambda g: budget[g["id"]], default=None)
            if dest is None or budget[dest["id"]] < size:
                blocked_by_space = True
                continue
            budget[dest["id"]] -= size
            remaining -= size
            moves.append({"from": label, "folder": folder, "files": nfiles, "size": size,
                          "size_human": human_size(size), "to": dest["name"],
                          "mdate": _safe_date(newest),
                          "years": round((now - newest) / YEAR_SECONDS, 1)})

        # ปิดท้าย: ยังขาดอยู่ และยังมีก้อนที่ยังไม่ได้ใช้ซึ่งปิดจบได้ - หยิบก้อนที่เล็กที่สุด
        # ที่พอ ดีกว่าปล่อยให้แผนค้างไว้ทั้งที่ทำให้จบได้
        if remaining > 0 and len(moves) < max_moves_per_drive:
            used = {(m["from"], m["folder"]) for m in moves}
            spare = [r for r in rows if (r[0], r[1]) not in used]
            fits = [r for r in spare if r[3] >= remaining] or spare
            fits.sort(key=lambda r: r[3])         # เล็กสุดที่ยังพอปิดจบ
            for label, folder, nfiles, size, newest in fits:
                dest = max((g for g in groups if g["id"] != s["id"]),
                           key=lambda g: budget[g["id"]], default=None)
                if dest is None or budget[dest["id"]] < size:
                    blocked_by_space = True
                    continue
                budget[dest["id"]] -= size
                remaining -= size
                moves.append({"from": label, "folder": folder, "files": nfiles, "size": size,
                              "size_human": human_size(size), "to": dest["name"],
                              "mdate": _safe_date(newest),
                              "years": round((now - newest) / YEAR_SECONDS, 1)})
                break

        moved = sum(m["size"] for m in moves)
        short = max(0, s["need"] - moved)
        if not short:
            reason = None
        elif not rows:
            reason = "ไม่มีโฟลเดอร์เก่าพอจะย้าย (งานบนไดรฟ์นี้ยังใหม่อยู่)"
        elif blocked_by_space:
            reason = "ปลายทางไม่มีที่ว่างพอแล้ว - ต้องหาไดรฟ์เพิ่ม หรือลบทิ้งแทน"
        else:
            reason = "ย้ายได้เท่าที่มีโฟลเดอร์เก่าให้ย้าย (ที่เหลือเป็นงานที่ยังใหม่)"
        plans.append({
            "drive": " + ".join(sorted(s["labels"])), "labels": s["labels"],
            "total_human": human_size(s["total"]),
            "free_before_human": human_size(s["free"]),
            "pct_before": round(s["pct"], 1),
            "pct_after": round((s["free"] + moved) / s["total"] * 100, 1),
            "need_human": human_size(s["need"]),
            "moved": moved, "moved_human": human_size(moved),
            "short": short, "short_human": human_size(short), "reason": reason,
            "scanned_days": round((now - s["scanned"]) / 86400) if s.get("scanned") else None,
            "moves": moves})

    destinations = [{"name": g["name"], "free_human": human_size(g["free"]),
                     "left_human": human_size(budget[g["id"]]), "labels": g["labels"]}
                    for g in groups if budget[g["id"]] > 0]
    destinations.sort(key=lambda d: d["name"])
    return {"target_pct": round(target_free * 100), "plans": plans,
            "destinations": destinations,
            "total_moved_human": human_size(sum(p["moved"] for p in plans)),
            "total_short": sum(p["short"] for p in plans),
            "total_short_human": human_size(sum(p["short"] for p in plans))}


def reclaim_consolidate(conn, min_side=1073741824, limit=15):
    """งานชื่อเดียวกันที่กระจายอยู่หลายไดรฟ์ - แยกให้ออกว่าเป็น 'สำเนาซ้ำ' (ลบฝั่งหนึ่งได้เลย)
    หรือ 'งานถูกแบ่ง' (ควรรวมไว้ลูกเดียว) ด้วยการดูว่าไฟล์ (ชื่อ+ขนาด) ซ้อนทับกันกี่ %
    ของฝั่งที่เล็กกว่า. min_side กันเคสกวนใจที่อีกฝั่งเป็นแค่ไฟล์งานไม่กี่ตัวบนเครื่อง"""
    def build():
        cands = conn.execute(
            "SELECT depth1, SUM(size) FROM files WHERE depth1 <> '' GROUP BY depth1 "
            "HAVING COUNT(DISTINCT drive_label) > 1 AND SUM(size) > ? "
            "ORDER BY SUM(size) DESC LIMIT ?", (min_side * 4, limit * 3)).fetchall()
        out = []
        for folder, total in cands:
            sides = conn.execute(
                "SELECT drive_label, COUNT(*), SUM(size) FROM files WHERE depth1 = ? "
                "GROUP BY drive_label ORDER BY SUM(size) DESC", (folder,)).fetchall()
            # ฝั่งเล็กต้องใหญ่พอจะมีความหมาย ทั้งแบบสัมบูรณ์และเทียบกับฝั่งใหญ่ -
            # ไม่งั้นโฟลเดอร์ทำงานไม่กี่ไฟล์บนเครื่องจะถูกรายงานว่าเป็น "งานถูกแบ่ง"
            if len(sides) < 2 or sides[1][2] < max(min_side, sides[0][2] * 0.05):
                continue
            a, b = sides[0][0], sides[1][0]
            overlap = conn.execute(
                "SELECT COALESCE(SUM(sz), 0) FROM ("
                " SELECT filename fn, size sz FROM files WHERE depth1=? AND drive_label=?"
                " INTERSECT"
                " SELECT filename, size FROM files WHERE depth1=? AND drive_label=?)",
                (folder, a, folder, b)).fetchone()[0]
            smaller = sides[1][2]
            ratio = (overlap / smaller * 100) if smaller else 0
            if ratio >= 80:
                verdict, advice = "copy", "สำเนาซ้ำเกือบทั้งก้อน - เก็บไว้ลูกเดียวก็พอ"
            elif ratio >= 20:
                verdict, advice = "partial", "ซ้ำกันบางส่วน - ตรวจก่อนว่าฝั่งไหนครบกว่า"
            else:
                verdict, advice = "split", "งานถูกแบ่งคนละไดรฟ์ - รวมไว้ลูกเดียวจะหาง่ายกว่า"
            out.append({"folder": folder, "total": total, "total_human": human_size(total),
                        "verdict": verdict, "advice": advice,
                        "overlap": overlap, "overlap_human": human_size(overlap),
                        "overlap_pct": round(ratio),
                        "sides": [{"drive": d, "files": n, "size": s,
                                   "size_human": human_size(s)} for d, n, s in sides]})
            if len(out) >= limit:
                break
        out.sort(key=lambda x: -(x["overlap"] if x["verdict"] == "copy" else 0))
        return out
    return _cached(conn, "consolidate", build)


def reclaim_move_markdown(plan):
    lines = ["# แผนย้ายของ", "",
             "> ย้ายเองด้วยมือ แล้ว **สแกนใหม่ทั้งไดรฟ์ต้นทางและปลายทาง** ไม่งั้นแคตตาล็อกจะยังจำที่เดิม", "",
             "สร้างโดย HDDCAT %s · %s" % (__version__, time.strftime("%Y-%m-%d %H:%M")),
             "เป้าหมาย: ทุกไดรฟ์เหลือที่ว่างอย่างน้อย %d%%" % plan["target_pct"], ""]
    for p in plan["plans"]:
        lines += ["## %s — ว่าง %s%% → %s%%" % (p["drive"], p["pct_before"], p["pct_after"]), ""]
        if not p["moves"]:
            lines += ["- ⚠️ ยังขาดอีก %s — %s" % (p["short_human"], p["reason"]), ""]
            continue
        for m in p["moves"]:
            note = "ไฟล์ใหม่สุด %s" % (m["mdate"] or "?")
            lines.append("- [ ] `%s` (%s, %s ไฟล์) → **%s**  _(%s)_"
                         % (m["folder"], m["size_human"], format(m["files"], ","),
                            m["to"], note))
        if p["short"]:
            lines.append("- ⚠️ ยังขาดอีก %s — %s" % (p["short_human"], p["reason"]))
        lines.append("")
    lines += ["---", "ที่ว่างที่ใช้คำนวณเป็นค่าจากตอนสแกนล่าสุด ไม่ใช่ค่าสด"]
    return "\n".join(lines) + "\n"


def reclaim_markdown(title, rows, note=""):
    """Markdown checklist - tick items off while deleting by hand, and it drops
    straight into Obsidian next to the export-obsidian notes."""
    total = sum(r.get("size", 0) for r in rows)
    lines = ["# " + title, ""]
    if note:
        lines += ["> " + note, ""]
    lines += ["สร้างโดย HDDCAT %s · %s" % (__version__, time.strftime("%Y-%m-%d %H:%M")), "",
              "รวม %s รายการ · คืนพื้นที่ได้ ~%s" % (format(len(rows), ","), human_size(total)), ""]
    by_drive = {}
    for r in rows:
        by_drive.setdefault(r["drive"], []).append(r)
    for drive in sorted(by_drive):
        items = by_drive[drive]
        lines += ["## %s — %s" % (drive, human_size(sum(i.get("size", 0) for i in items))), ""]
        for r in items:
            extra = []
            if r.get("mdate"):
                extra.append("แก้ไขล่าสุด " + r["mdate"])
            if r.get("files", 1) > 1:
                extra.append("%s ไฟล์" % format(r["files"], ","))
            if r.get("copies_elsewhere"):
                extra.append("มีสำเนาอีก %d ไดรฟ์" % r["copies_elsewhere"])
            suffix = ("  _(%s)_" % " · ".join(extra)) if extra else ""
            lines.append("- [ ] `%s` — **%s**%s" % (r["path"], r["size_human"], suffix))
        lines.append("")
    lines += ["---", "path เป็นตำแหน่งภายในไดรฟ์นั้น · HDDCAT ไม่ลบไฟล์ให้ "
              "รายการนี้ไว้ตรวจแล้วลบเอง"]
    return "\n".join(lines) + "\n"


def cmd_reclaim(args):
    conn = get_conn(args.db)
    if args.junk or not (args.big_old or args.by_type or args.move_plan
                          or args.consolidate):
        print("=== ของที่ลบได้ (cache/ไฟล์ขยะ) ===")
        total = 0
        for r in reclaim_junk_summary(conn):
            if not r["files"]:
                continue
            total += r["bytes"]
            tier = "ลบได้" if r["tier"] == "safe" else "ดูก่อน"
            print("  [%s] %-38s %8s ไฟล์  %9s"
                  % (tier, r["label"], format(r["files"], ","), r["bytes_human"]))
        print("  รวมคืนได้ ~%s\n" % human_size(total))
    if args.big_old:
        rows = reclaim_mark_duplicates(conn, reclaim_bigold(
            conn, int(args.min_gb * 1024 ** 3), args.years,
            mode="folder" if args.folders else "file", limit=args.limit))
        kind = "โฟลเดอร์" if args.folders else "ไฟล์"
        print("=== %sใหญ่ที่ไม่ถูกแตะเกิน %s ปี (>= %sGB) ==="
              % (kind, args.years, args.min_gb))
        for r in rows:
            dup = ("  [มีสำเนาอีก %d ไดรฟ์]" % r["copies_elsewhere"]) if r.get("copies_elsewhere") else ""
            print("  [%s] %s  %s (ล่าสุด %s)%s"
                  % (r["drive"], r["path"], r["size_human"], r["mdate"] or "?", dup))
        print("  รวม %d รายการ ~%s\n" % (len(rows), human_size(sum(r["size"] for r in rows))))
        if args.md:
            with open(args.md, "w", encoding="utf-8") as f:
                f.write(reclaim_markdown("%sใหญ่ที่ไม่ถูกแตะเกิน %s ปี" % (kind, args.years), rows))
            print("  เขียน checklist ไปที่ %s" % args.md)
    if args.by_type:
        print("=== พื้นที่หายไปไหน ===")
        for r in reclaim_by_type(conn)["total"]:
            print("  %-22s %9s ไฟล์  %9s"
                  % (r["label"], format(r["files"], ","), r["bytes_human"]))
        print()
    if args.move_plan:
        plan = reclaim_move_plan(conn, target_free=args.target_free / 100.0)
        print("=== แผนย้ายของ (เป้าหมาย: ทุกไดรฟ์ว่าง >= %d%%) ===" % plan["target_pct"])
        for p in plan["plans"]:
            if not p["moves"] and not p["short"]:
                continue
            print("  [%s] ว่าง %s%% -> %s%% (ต้องเคลียร์ %s)"
                  % (p["drive"], p["pct_before"], p["pct_after"], p["need_human"]))
            for m in p["moves"]:
                print("     ย้าย %s (%s) -> %s" % (m["folder"], m["size_human"], m["to"]))
            if p["short"]:
                print("     ! ยังขาดอีก %s - %s" % (p["short_human"], p["reason"]))
        print("  รวมย้ายได้ %s%s\n"
              % (plan["total_moved_human"],
                 (" · ยังไม่มีที่ไป " + plan["total_short_human"])
                 if plan["total_short_human"] not in ("0B", "0.0B") else ""))
        if args.md:
            with open(args.md, "w", encoding="utf-8") as f:
                f.write(reclaim_move_markdown(plan))
            print("  เขียนแผนไปที่ %s" % args.md)
    if args.consolidate:
        print("=== งานเดียวกันอยู่หลายไดรฟ์ ===")
        for r in reclaim_consolidate(conn):
            print("  %s (%s) - ซ้อนทับ %s%% -> %s"
                  % (r["folder"], r["total_human"], r["overlap_pct"], r["advice"]))
            for s in r["sides"][:3]:
                print("     [%s] %s ไฟล์ %s" % (s["drive"], format(s["files"], ","), s["size_human"]))
        print()
    bad = reclaim_bad_mtime(conn)
    if bad["files"]:
        print("หมายเหตุ: มี %s ไฟล์ (%s) ที่วันที่แก้ไขเชื่อไม่ได้ (อนาคต/ก่อนปี 2000) "
              "- ไม่ถูกนับในรายการ 'ไม่ถูกแตะนาน'"
              % (format(bad["files"], ","), bad["bytes_human"]))
    conn.close()


def cmd_forget(args):
    conn = get_conn(args.db)
    if not args.yes:
        n = conn.execute("SELECT COUNT(*) FROM files WHERE drive_label=?", (args.label,)).fetchone()[0]
        print(f"จะลบ '{args.label}' ({n} ไฟล์) ออกจาก catalog - ไฟล์จริงบนไดรฟ์ไม่ถูกแตะ")
        print(f"ยืนยันด้วย: python3 catalog.py forget {args.label} --yes")
        return
    n = forget_drive(conn, args.label)
    if n is None:
        print(f"ไม่พบ drive '{args.label}' ใน catalog")
    else:
        print(f"ลบ '{args.label}' ออกจาก catalog แล้ว ({n} ไฟล์) - ไฟล์จริงไม่ถูกแตะ")


def cmd_open(args):
    conn = get_conn(args.db)
    if args.set_path:
        try:
            saved = remember_drive_mount(conn, args.label, args.set_path)
        except ValueError as e:
            print(f"ERROR: {e}")
            sys.exit(1)
        print(f"จำแล้ว: '{args.label}' อยู่ที่ {saved}")
    loc = locate_on_drive(conn, args.label, args.relpath)
    conn.close()
    if not loc["ok"]:
        print(f"ERROR: {loc['error']}")
        if loc["reason"] == "not_plugged":
            print(f"ถ้าเสียบอยู่แล้วแต่ยังหาไม่เจอ บอก path ให้รู้ด้วย: "
                  f"python3 catalog.py open {args.label} --set-path /Volumes/...")
        sys.exit(1)
    if running_translated():
        print("WARNING: " + ROSETTA_HINT)
    if not loc["exact"]:
        print("ไม่เจอ path นั้นแล้ว (ย้าย/เปลี่ยนชื่อไปหรือเปล่า) - เปิดโฟลเดอร์แม่ที่ใกล้ที่สุดแทน")
    print(f"เปิด {loc['path']}")
    reveal_in_file_manager(loc["path"])


# ------------------------------------------------------------------ MCP server
# Exposes the catalog to an AI assistant over MCP (stdio). The point is that a
# catalog is more useful asked than dumped: "which drive is tightest?" then
# "what's old on it?" then "where should it go?" - a static JSON export answers
# only the questions you thought of while writing it.
#
# Read-only by design. scan/forget are NOT exposed: one mutates for minutes,
# the other deletes catalog rows. `reveal` is the single side effect and it
# only opens a Finder window.
#
# stdio transport = newline-delimited JSON-RPC 2.0. NOTHING may print to stdout
# except protocol messages - diagnostics go to stderr.

MCP_PROTOCOL_VERSION = "2025-06-18"

MCP_TOOLS = [
    {
        "name": "list_drives",
        "description": "ทุกไดรฟ์ใน catalog พร้อมพื้นที่ว่าง/ความจุ จำนวนไฟล์ และวันที่สแกนล่าสุด "
                       "ใช้ได้แม้ไม่ได้เสียบไดรฟ์ ฟิลด์ plugged_in บอกว่าลูกไหนเข้าถึงได้ตอนนี้ "
                       "(free_pct น้อย = ตึง) เริ่มจากเครื่องมือนี้เสมอเมื่อถามเรื่องพื้นที่",
        "inputSchema": {"type": "object", "properties": {}},
    },
    {
        "name": "search_files",
        "description": "ค้นไฟล์ตามชื่อทั่วทุกไดรฟ์ ตอบว่าไฟล์อยู่ไดรฟ์ไหน path อะไร ขนาดเท่าไร "
                       "ใช้ตอบ 'ไฟล์นี้อยู่ไหน' โดยไม่ต้องเสียบไดรฟ์",
        "inputSchema": {
            "type": "object",
            "properties": {
                "query": {"type": "string", "description": "คำในชื่อไฟล์"},
                "limit": {"type": "integer", "description": "จำนวนแถวสูงสุด (ค่าเริ่มต้น 50)"},
            },
            "required": ["query"],
        },
    },
    {
        "name": "list_projects",
        "description": "โฟลเดอร์งานทั้งหมดพร้อมขนาด จำนวนไฟล์ ไดรฟ์ ชื่อ client และวันที่ของงาน "
                       "ใช้ตอบ 'งานไหนกินที่เยอะสุด' หรือ 'ไดรฟ์นี้มีงานอะไรบ้าง' "
                       "(สแกนทั้ง catalog ใช้เวลาไม่กี่วินาที)",
        "inputSchema": {
            "type": "object",
            "properties": {
                "drive": {"type": "string", "description": "กรองเฉพาะไดรฟ์นี้ (label) เว้นว่าง = ทุกไดรฟ์"},
                "sort": {"type": "string", "enum": ["size", "client"],
                         "description": "size = ใหญ่ไปเล็ก (ค่าเริ่มต้น), client = จัดกลุ่มตาม client แล้ววันที่"},
                "limit": {"type": "integer", "description": "จำนวนแถวสูงสุด (ค่าเริ่มต้น 40)"},
            },
        },
    },
    {
        "name": "list_files_in_project",
        "description": "ไฟล์ข้างในโฟลเดอร์งานหนึ่ง ใช้ดูว่างานก้อนนี้มีอะไรอยู่ก่อนตัดสินใจย้าย/ลบ",
        "inputSchema": {
            "type": "object",
            "properties": {
                "drive": {"type": "string"},
                "folder": {"type": "string", "description": "path โฟลเดอร์ตามที่ list_projects คืนมา"},
                "limit": {"type": "integer", "description": "ค่าเริ่มต้น 100"},
            },
            "required": ["drive", "folder"],
        },
    },
    {
        "name": "find_reclaimable",
        "description": "cache/ไฟล์ขยะที่โปรแกรมสร้างใหม่ได้ (Premiere previews, .pek/.cfa, "
                       "Lightroom previews, proxy, Auto-Save ฯลฯ) แยกเป็นกฎ ๆ พร้อมขนาดที่คืนได้ "
                       "tier=safe คือลบได้ปลอดภัย tier=review คือควรดูก่อน "
                       "ใส่ rule เพื่อขอรายชื่อไฟล์ของกฎนั้น",
        "inputSchema": {
            "type": "object",
            "properties": {
                "rule": {"type": "string", "description": "id ของกฎ เว้นว่าง = สรุปทุกกฎ"},
                "limit": {"type": "integer", "description": "จำนวนไฟล์เมื่อระบุ rule (ค่าเริ่มต้น 50)"},
            },
        },
    },
    {
        "name": "find_archive_candidates",
        "description": "งานใหญ่ที่ไม่ได้แตะมานาน — ผู้สมัครสำหรับ archive "
                       "เรียงตามขนาด×อายุ เลือกได้ว่านับรายไฟล์หรือรายโฟลเดอร์งาน "
                       "ตอบพร้อมยอดรวมจริงที่ไม่ติด limit",
        "inputSchema": {
            "type": "object",
            "properties": {
                "min_gb": {"type": "number", "description": "ขนาดขั้นต่ำ GB (ค่าเริ่มต้น 50 สำหรับโฟลเดอร์, 1 สำหรับไฟล์)"},
                "years": {"type": "number", "description": "ไม่ถูกแตะมากี่ปี (ค่าเริ่มต้น 2)"},
                "mode": {"type": "string", "enum": ["folder", "file"], "description": "ค่าเริ่มต้น folder"},
                "drive": {"type": "string", "description": "กรองเฉพาะไดรฟ์นี้"},
                "limit": {"type": "integer", "description": "ค่าเริ่มต้น 30"},
            },
        },
    },
    {
        "name": "find_duplicate_projects",
        "description": "งานชื่อเดียวกันที่อยู่หลายไดรฟ์ แยกให้ว่าเป็น 'สำเนาซ้ำ' (copy — ลบฝั่งหนึ่งได้) "
                       "หรือ 'งานถูกแบ่ง' (split — ควรรวมไว้ลูกเดียว) โดยดูจาก % ที่ไฟล์ซ้อนทับกันจริง "
                       "ไม่ได้เดาจากชื่อ · ใช้เวลาราว 5-7 วินาที",
        "inputSchema": {
            "type": "object",
            "properties": {"limit": {"type": "integer", "description": "ค่าเริ่มต้น 15"}},
        },
    },
    {
        "name": "get_move_plan",
        "description": "แผนย้ายของที่ HDDCAT คำนวณเอง: ไดรฟ์ที่ใกล้เต็มควรย้ายโฟลเดอร์ไหนไปไดรฟ์ไหน "
                       "เพื่อให้ทุกลูกเหลือที่ว่างถึงเป้า · จับกลุ่มไดรฟ์ที่เป็นดิสก์ลูกเดียวกันก่อน "
                       "(หลาย label อาจเป็น SSD ก้อนเดียว) และเช็คว่าปลายทางรับไหวจริง "
                       "ใช้อันนี้เป็นฐานก่อนเสนอแผนเอง",
        "inputSchema": {
            "type": "object",
            "properties": {
                "target_free_pct": {"type": "number", "description": "เป้าที่ว่างต่อไดรฟ์ เป็น % (ค่าเริ่มต้น 15)"},
            },
        },
    },
    {
        "name": "space_by_type",
        "description": "พื้นที่หายไปกับไฟล์ชนิดไหน (วิดีโอ/ภาพ/RAW/เสียง/cache/…) แยกรายไดรฟ์และรวม",
        "inputSchema": {
            "type": "object",
            "properties": {"drive": {"type": "string", "description": "กรองเฉพาะไดรฟ์นี้"}},
        },
    },
    {
        "name": "reveal_in_finder",
        "description": "เปิดโฟลเดอร์/ไฟล์จริงใน Finder — ทำได้เฉพาะตอนไดรฟ์ลูกนั้นเสียบอยู่ "
                       "เป็นเครื่องมือเดียวในชุดนี้ที่มีผลข้างเคียง (แค่เปิดหน้าต่าง ไม่แตะไฟล์)",
        "inputSchema": {
            "type": "object",
            "properties": {
                "drive": {"type": "string"},
                "relpath": {"type": "string", "description": "path ในไดรฟ์ เว้นว่าง = รากไดรฟ์"},
            },
            "required": ["drive"],
        },
    },
]


def _mcp_drives(conn):
    out = []
    for d in drives_overview(conn):
        total, free = d["total_bytes"], d["free_bytes"]
        mount = resolve_drive_mount(conn, d["label"])
        out.append({
            "drive": d["label"],
            "files": d["files"],
            "cataloged_size": human_size(d["bytes"]),
            "capacity": human_size(total) if total else None,
            "free": human_size(free) if free is not None else None,
            "free_pct": round(free / total * 100, 1) if total else None,
            "last_scanned": time.strftime("%Y-%m-%d", time.localtime(d["last_scanned"]))
                            if d["last_scanned"] else None,
            "plugged_in": bool(mount),
            "mounted_at": mount,
        })
    return {"drives": out,
            "note": "ข้อมูลมาจาก catalog ที่สแกนไว้ ดูได้แม้ไดรฟ์ไม่ได้เสียบ "
                    "(plugged_in=false คือตอนนี้ไม่ได้เสียบ แต่ข้อมูลยังใช้ได้)"}


def _mcp_projects(conn, drive=None, sort="size", limit=40):
    folders = sort_folders(list(smart_folders_cached(conn)),
                           sort if sort in ("client", "size") else "size")
    if drive:
        folders = [f for f in folders if f["drive"] == drive]
    total = len(folders)
    out = []
    for f in folders[:limit]:
        out.append({"drive": f["drive"], "folder": f["folder"], "size": human_size(f["size"]),
                    "size_bytes": f["size"], "files": f.get("count"),
                    "client": f.get("client"), "job": f.get("job"),
                    "date": f.get("date"), "date_normalized": f.get("dnorm")})
    return {"projects": out, "shown": len(out), "total_matching": total}


def _mcp_call(db_path, name, a):
    conn = get_conn(db_path)
    try:
        if name == "list_drives":
            return _mcp_drives(conn)

        if name == "search_files":
            limit = int(a.get("limit") or 50)
            rows = search_files(conn, a["query"], limit=limit)
            return {"matches": [{"drive": d, "path": rp, "size": human_size(sz),
                                 "modified": time.strftime("%Y-%m-%d", time.localtime(mt))}
                                for d, rp, sz, mt in rows],
                    "count": len(rows)}

        if name == "list_projects":
            return _mcp_projects(conn, a.get("drive"), a.get("sort", "size"),
                                 int(a.get("limit") or 40))

        if name == "list_files_in_project":
            rows = files_in_folder(conn, a["drive"], a["folder"], int(a.get("limit") or 100))
            return {"files": [{"path": r["relpath"], "size": r["size_human"],
                               "modified": r["mdate"]} for r in rows], "count": len(rows)}

        if name == "find_reclaimable":
            rule = a.get("rule")
            if rule:
                rows = reclaim_junk_files(conn, rule, limit=int(a.get("limit") or 50))
                return {"rule": rule, "files": rows, "count": len(rows)}
            s = reclaim_junk_summary(conn)
            rules = [r for r in s if r["files"]]
            return {"rules": [{"id": r["id"], "label": r["label"], "files": r["files"],
                               "size": r["bytes_human"], "size_bytes": r["bytes"],
                               "tier": r["tier"], "note": r.get("note")} for r in rules],
                    "total_reclaimable": human_size(sum(r["bytes"] for r in rules)),
                    "note": "tier=safe ลบได้ · tier=review ควรดูก่อน (เช่น Auto-Save คือไฟล์โปรเจกต์สำรอง) "
                            "· HDDCAT ไม่ลบไฟล์ให้ ต้องลบเอง"}

        if name == "find_archive_candidates":
            mode = a.get("mode") or "folder"
            default_gb = 50 if mode == "folder" else 1
            min_bytes = int(float(a.get("min_gb") or default_gb) * 1024 ** 3)
            years = float(a.get("years") or 2)
            drive = a.get("drive") or None
            limit = int(a.get("limit") or 30)
            rows = reclaim_bigold(conn, min_bytes, years, drive=drive, mode=mode, limit=limit)
            total = reclaim_bigold_total(conn, min_bytes, years, drive=drive, mode=mode)
            return {"criteria": {"mode": mode, "min_gb": min_bytes / 1024 ** 3,
                                 "untouched_years": years, "drive": drive},
                    "candidates": rows, "shown": len(rows), "total": total,
                    "note": "total คือยอดรวมทุกแถวที่เข้าเงื่อนไข ไม่ใช่แค่แถวที่แสดง"}

        if name == "find_duplicate_projects":
            rows = reclaim_consolidate(conn, limit=int(a.get("limit") or 15))
            return {"groups": rows,
                    "note": "verdict=copy คือไฟล์ซ้อนทับกันมากจนถือเป็นสำเนาซ้ำ "
                            "(เก็บลูกเดียวพอ) · verdict=split คืองานเดียวกันถูกแบ่งไว้หลายลูก"}

        if name == "get_move_plan":
            target = float(a.get("target_free_pct") or 15) / 100.0
            return reclaim_move_plan(conn, target_free=target)

        if name == "space_by_type":
            data = reclaim_by_type(conn)
            drive = a.get("drive")
            if drive and drive in (data.get("drives") or {}):
                return {"drive": drive, "types": data["drives"][drive]}
            return {"total": data.get("total"), "drives": list((data.get("drives") or {}).keys()),
                    "note": "ใส่ drive เพื่อดูแยกรายไดรฟ์"}

        if name == "reveal_in_finder":
            if running_translated():
                return {"ok": False, "error": ROSETTA_HINT}
            loc = locate_on_drive(conn, a["drive"], a.get("relpath", ""))
            if not loc["ok"]:
                return loc
            reveal_in_file_manager(loc["path"])
            return {"ok": True, "opened": loc["path"], "exact_match": loc["exact"]}

        return {"error": "ไม่รู้จักเครื่องมือ '%s'" % name}
    finally:
        conn.close()


def _mcp_write(msg):
    sys.stdout.write(json.dumps(msg, ensure_ascii=False) + "\n")
    sys.stdout.flush()


# --------------------------------------------------------- MCP setup helper
# The MCP server is useless to someone who cannot work out how to point their
# AI client at it, and the audience for this app does not open Terminal. So the
# app works the wiring out for itself and hands over a command to paste - or
# writes the Claude Desktop config directly, on request.

CLAUDE_DESKTOP_CONFIG = os.path.expanduser(
    "~/Library/Application Support/Claude/claude_desktop_config.json")


def mcp_setup_info(db_path):
    """Everything needed to connect an AI client to this catalog."""
    # prefer Apple's stub over the resolved Command Line Tools path: it survives
    # CLT updates, and it is the interpreter the .app itself runs on (python.org
    # builds ship without CA certs, which breaks the update check)
    py = "/usr/bin/python3" if os.path.exists("/usr/bin/python3") else (sys.executable or "python3")
    script = os.path.abspath(__file__)
    db = os.path.abspath(os.path.expanduser(db_path))
    cli = "claude mcp add hddcat -s user -- %s %s --db %s mcp" % (py, script, db)
    desktop_entry = {"command": py, "args": [script, "--db", db, "mcp"]}
    installed, configured = False, False
    try:
        installed = os.path.isdir(os.path.dirname(CLAUDE_DESKTOP_CONFIG))
        if os.path.isfile(CLAUDE_DESKTOP_CONFIG):
            with open(CLAUDE_DESKTOP_CONFIG, encoding="utf-8") as f:
                configured = "hddcat" in (json.load(f).get("mcpServers") or {})
    except Exception:
        pass
    return {"python": py, "script": script, "db": db, "cli_command": cli,
            "desktop_entry": desktop_entry, "desktop_config": CLAUDE_DESKTOP_CONFIG,
            "desktop_installed": installed, "desktop_configured": configured}


def mcp_write_desktop_config(db_path, config_path=None):
    """Add (or refresh) the hddcat entry in Claude Desktop's config.

    Merges into whatever is already there and backs the file up first - this is
    the user's own config and may well list other servers."""
    path = config_path or CLAUDE_DESKTOP_CONFIG
    info = mcp_setup_info(db_path)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    data, backup = {}, None
    if os.path.isfile(path):
        with open(path, encoding="utf-8") as f:
            raw = f.read().strip()
        if raw:
            try:
                data = json.loads(raw)
            except ValueError:
                raise ValueError("ไฟล์ config ของ Claude Desktop อ่านไม่ออก (JSON เสีย) "
                                 "แก้ไฟล์นี้ก่อน: %s" % path)
        backup = path + ".hddcat-backup"
        with open(backup, "w", encoding="utf-8") as f:
            f.write(raw)
    servers = data.setdefault("mcpServers", {})
    servers["hddcat"] = info["desktop_entry"]
    with open(path, "w", encoding="utf-8") as f:
        f.write(json.dumps(data, ensure_ascii=False, indent=2))
    return {"path": path, "backup": backup, "others": [k for k in servers if k != "hddcat"]}


def cmd_mcp_setup(args):
    info = mcp_setup_info(args.db)
    if args.desktop:
        try:
            res = mcp_write_desktop_config(args.db)
        except ValueError as e:
            print("ERROR: %s" % e)
            sys.exit(1)
        print("เขียน config ให้ Claude Desktop แล้ว: %s" % res["path"])
        if res["backup"]:
            print("สำรองของเดิมไว้ที่: %s" % res["backup"])
        if res["others"]:
            print("MCP server อื่นในไฟล์ยังอยู่ครบ: %s" % ", ".join(res["others"]))
        print("ปิดแล้วเปิด Claude Desktop ใหม่ แล้วลองถามว่า \"ไดรฟ์ไหนใกล้เต็ม\"")
        return
    print("Claude Code — วางบรรทัดนี้ใน Terminal:\n")
    print("  %s\n" % info["cli_command"])
    if info["desktop_configured"]:
        print("Claude Desktop — ตั้งค่าไว้แล้ว")
    elif info["desktop_installed"]:
        print("Claude Desktop — ตั้งให้อัตโนมัติได้ด้วย:\n")
        print("  python3 %s --db %s mcp --setup --desktop\n" % (info["script"], info["db"]))
    print("catalog ที่จะให้ AI อ่าน: %s" % info["db"])


def cmd_mcp(args):
    """MCP server over stdio. Speaks newline-delimited JSON-RPC 2.0."""
    db_path = args.db
    sys.stderr.write("HDDCAT MCP server %s · db=%s\n" % (__version__, db_path))
    sys.stderr.flush()
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        try:
            req = json.loads(line)
        except ValueError:
            continue
        rid = req.get("id")
        method = req.get("method") or ""
        # notifications carry no id and must not be answered
        if rid is None and method.startswith("notifications/"):
            continue
        try:
            if method == "initialize":
                asked = (req.get("params") or {}).get("protocolVersion")
                result = {
                    "protocolVersion": asked or MCP_PROTOCOL_VERSION,
                    "capabilities": {"tools": {}},
                    "serverInfo": {"name": "hddcat", "version": __version__},
                }
            elif method == "tools/list":
                result = {"tools": MCP_TOOLS}
            elif method == "tools/call":
                p = req.get("params") or {}
                data = _mcp_call(db_path, p.get("name"), p.get("arguments") or {})
                result = {"content": [{"type": "text",
                                       "text": json.dumps(data, ensure_ascii=False, indent=1)}]}
            elif method == "ping":
                result = {}
            else:
                if rid is not None:
                    _mcp_write({"jsonrpc": "2.0", "id": rid,
                                "error": {"code": -32601, "message": "ไม่รองรับ method '%s'" % method}})
                continue
            if rid is not None:
                _mcp_write({"jsonrpc": "2.0", "id": rid, "result": result})
        except Exception as e:
            if rid is not None:
                _mcp_write({"jsonrpc": "2.0", "id": rid,
                            "error": {"code": -32603, "message": "%s: %s" % (type(e).__name__, e)}})


_DIST_README = """# HDDCAT 🐈💾 — Every File You Own. One Search Away.

สแกนฮาร์ดดิสก์ทุกลูกของคุณเข้า catalog เดียว ค้นเจอทุกไฟล์ในเสี้ยววินาที
โดยไม่ต้องเสียบไดรฟ์ — ข้อมูลทั้งหมดอยู่ในเครื่องคุณ 100% ไม่มี cloud

## วิธีเปิดใช้ (macOS)

1. แตกไฟล์ zip แล้วลาก HDDCAT.app ไปไว้ที่ไหนก็ได้ (เช่น โฟลเดอร์ Applications)
2. **คลิกขวา** ที่ HDDCAT.app แล้วเลือก **Open** (ครั้งแรกครั้งเดียว — macOS ถามยืนยัน
   เพราะแอปมาจากอินเทอร์เน็ต) ครั้งต่อไปดับเบิลคลิกได้เลย

   > ถ้าใช้ macOS 15 (Sequoia) ขึ้นไปแล้วคลิกขวาไม่มีผล: เปิด System Settings > Privacy & Security
   > เลื่อนลงล่างสุด จะเห็นข้อความว่า HDDCAT ถูกบล็อก ให้กด "Open Anyway" แล้วยืนยันอีกครั้ง —
   > ทำครั้งแรกครั้งเดียวเช่นกัน

3. HDDCAT เปิดเป็นหน้าต่างของตัวเอง (ไม่ใช้เบราว์เซอร์แล้วตั้งแต่ v1.2.0) — ปิดโปรแกรมด้วย ⌘Q
   หรือคลิกขวาที่ไอคอนแมวใน Dock แล้วเลือก Quit

> ครั้งแรก ถ้าเครื่องยังไม่มี python3 ระบบจะเด้งหน้าต่างชวนติดตั้ง
> "Command Line Developer Tools" — กด Install รอสักครู่ แล้วเปิดใหม่อีกครั้ง

## ข้อมูลอยู่ที่ไหน?

ทุกอย่างอยู่ในโฟลเดอร์ ~/HDDCAT (ไฟล์ catalog.db) — ไม่มีอะไรถูกส่งออกจากเครื่องคุณ
อยากย้ายเครื่องก็ก๊อปโฟลเดอร์นี้ไป

แอปเช็คเวอร์ชันใหม่จาก hddcat.tnmlab.dev วันละครั้ง (ส่งแค่หมายเลขเวอร์ชัน ปิดได้ในแถบแจ้งเตือน)

## ใช้จาก Terminal ก็ได้

    python3 catalog.py scan /Volumes/ไดรฟ์ของคุณ --label ชื่อไดรฟ์
    python3 catalog.py search คำค้น
    python3 catalog.py reclaim --big-old --md เคลียร์พื้นที่.md
    python3 catalog.py open ชื่อไดรฟ์ "โฟลเดอร์/ในไดรฟ์"
    python3 catalog.py serve

## เปิดโฟลเดอร์จริงได้เลย ถ้าเสียบไดรฟ์อยู่

ทุกแถวในคลังงาน ผลค้นหา และแท็บ "เคลียร์พื้นที่" มีปุ่ม **เปิดโฟลเดอร์ / เปิด** — กดแล้วเด้ง Finder
ไปที่ของจริงบนไดรฟ์ทันที ถ้ายังไม่ได้เสียบไดรฟ์ลูกนั้น ปุ่มจะเป็นสีเทากดไม่ได้
และบอกว่าต้องเสียบลูกไหน

ไดรฟ์ที่สแกนไว้ตั้งแต่ก่อนมีฟีเจอร์นี้ HDDCAT อาจยังไม่รู้ว่ามันอยู่ที่ไหน —
ไปที่แท็บ "ไดรฟ์" กด **บอกที่อยู่ไดรฟ์** แล้วใส่ path ครั้งเดียว (ไม่ต้องสแกนใหม่)

ปุ่ม "คัดลอก path ทั้งก้อน" ในหน้าเคลียร์พื้นที่ ถ้าไดรฟ์เสียบอยู่จะได้ path เต็มที่เอาไป
วางใน Terminal ได้เลย ถ้าไม่ได้เสียบก็ยังได้ `[ชื่อไดรฟ์] path` แบบเดิม

---
MIT License · © 2026 [Touchnewmedia Co., Ltd.](https://www.thetnm.com)
GitHub: https://github.com/korakotcha06-dev/hddcat · ☕ https://www.buymeacoffee.com/korakot
"""

_DIST_LICENSE = """MIT License

Copyright (c) 2026 Touchnewmedia Co., Ltd.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
"""

_DIST_INFO_PLIST = """<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
    <key>CFBundleName</key>
    <string>HDDCAT</string>
    <key>CFBundleDisplayName</key>
    <string>HDDCAT</string>
    <key>CFBundleIdentifier</key>
    <string>dev.tnmlab.hddcat</string>
    <key>CFBundleVersion</key>
    <string>{version}</string>
    <key>CFBundleShortVersionString</key>
    <string>{version}</string>
    <key>CFBundleIconFile</key>
    <string>HDDCAT</string>
    <key>CFBundleExecutable</key>
    <string>HDDCAT</string>
    <key>CFBundlePackageType</key>
    <string>APPL</string>
    <key>LSMinimumSystemVersion</key>
    <string>11.0</string>
    <key>NSHighResolutionCapable</key>
    <true/>
</dict>
</plist>
"""

# Fallback executable, used only when the native shell can't be compiled (no
# Xcode Command Line Tools). Opens the web UI in the user's default browser -
# what every release before 1.2.0 did. Keeps all user data under ~/HDDCAT (not
# wherever the .app happens to be dragged to - /Applications is typically not
# user-writable).
_DIST_APP_LAUNCHER = (
    '#!/bin/bash\n'
    'BUNDLE="$(cd "$(dirname "$0")/../.." && pwd)"\n'
    'mkdir -p "$HOME/HDDCAT"\n'
    'cd "$HOME/HDDCAT"\n'
    'exec /usr/bin/env python3 "$BUNDLE/Contents/Resources/catalog.py" serve\n'
)


def _build_app_shell(root):
    """Compile shell/HDDCATShell.swift - the native window HDDCAT.app opens.
    Returns its bytes, or None when the machine can't build it (no Command Line
    Tools), in which case the caller falls back to the old browser launcher."""
    script = os.path.join(root, "shell", "build-shell.sh")
    if not os.path.isfile(script):
        print("WARN: ไม่พบ shell/build-shell.sh - จะใช้ launcher แบบเปิดเบราว์เซอร์แทน")
        return None
    if shutil.which("swiftc") is None and subprocess.call(
            ["xcrun", "-f", "swiftc"], stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL) != 0:
        print("WARN: ไม่พบ swiftc (ต้องมี Xcode Command Line Tools) - "
              "จะใช้ launcher แบบเปิดเบราว์เซอร์แทน")
        return None
    print("กำลัง build native shell (shell/build-shell.sh)…")
    if subprocess.call(["/bin/bash", script]) != 0:
        print("WARN: build shell ไม่ผ่าน - จะใช้ launcher แบบเปิดเบราว์เซอร์แทน")
        return None
    binary = os.path.join(root, "shell", "build", "HDDCAT")
    if not os.path.isfile(binary):
        print("WARN: build shell ไม่ได้ไฟล์ผลลัพธ์ - จะใช้ launcher แบบเปิดเบราว์เซอร์แทน")
        return None
    with open(binary, "rb") as f:
        return f.read()


def cmd_build_dist(args):
    """Build dist/HDDCAT.zip - a self-contained HDDCAT/ folder with a real,
    double-clickable HDDCAT.app (cat icon, shows in the Dock) plus a plain
    catalog.py copy for Terminal users, README and LICENSE. Never bundles
    catalog.db - that's per-machine/private.

    Since 1.2.0 the .app's executable is the compiled Swift shell, which opens
    the UI in its own window instead of the user's browser. If that can't be
    compiled here the zip falls back to the old bash launcher, which still
    works - it just opens a browser tab."""
    root = os.path.dirname(os.path.abspath(__file__))
    dist_dir = os.path.join(root, "dist")
    os.makedirs(dist_dir, exist_ok=True)
    zip_path = os.path.join(dist_dir, "HDDCAT.zip")
    now = time.localtime()[:6]

    icns_path = os.path.join(root, "icon-work", "HDDCAT.icns")
    if not os.path.isfile(icns_path):
        print(f"ERROR: ไม่พบไฟล์ไอคอน {icns_path}")
        print("สร้างก่อนด้วย qlmanage/iconutil (ดูขั้นตอนใน R11 ของแผน) แล้วค่อยรัน build-dist ใหม่")
        sys.exit(1)
    with open(icns_path, "rb") as f:
        icns_bytes = f.read()

    shell_bytes = _build_app_shell(root)

    plist = _DIST_INFO_PLIST.format(version=__version__)

    # The .app is assembled on disk first so codesign can sign it as a real
    # bundle. Signing only the executable leaves the bundle half-signed, which
    # macOS reports as "app is damaged" instead of the normal unidentified-
    # developer prompt.
    staging = tempfile.mkdtemp(prefix="hddcat-app-")
    app_dir = os.path.join(staging, "HDDCAT.app")
    macos_dir = os.path.join(app_dir, "Contents", "MacOS")
    res_dir = os.path.join(app_dir, "Contents", "Resources")
    os.makedirs(macos_dir)
    os.makedirs(res_dir)
    with open(os.path.join(app_dir, "Contents", "Info.plist"), "w", encoding="utf-8") as f:
        f.write(plist)
    exe_path = os.path.join(macos_dir, "HDDCAT")
    if shell_bytes:
        with open(exe_path, "wb") as f:
            f.write(shell_bytes)
    else:
        with open(exe_path, "w", encoding="utf-8") as f:
            f.write(_DIST_APP_LAUNCHER)
    os.chmod(exe_path, 0o755)
    with open(os.path.join(res_dir, "HDDCAT.icns"), "wb") as f:
        f.write(icns_bytes)
    shutil.copyfile(os.path.abspath(__file__), os.path.join(res_dir, "catalog.py"))
    # (no assets/ folder: the Home hero is embedded in catalog.py itself. The
    # GET /assets/<name> route stays for anyone theming their own copy.)

    signed = False
    if shell_bytes:
        # ad-hoc ("-") signature: free, no Apple Developer ID, and enough for
        # macOS on Apple Silicon to execute the binary at all
        if subprocess.call(["codesign", "--force", "--deep", "--sign", "-", app_dir],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) == 0 and \
           subprocess.call(["codesign", "--verify", "--deep", "--strict", app_dir],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) == 0:
            signed = True
        else:
            print("WARN: เซ็น .app (ad-hoc) ไม่สำเร็จ - แอปอาจเปิดไม่ได้บนเครื่อง Apple Silicon")

    entries = []
    with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as zf:
        # plain copy at the top level, for Terminal/CLI users
        zf.write(os.path.abspath(__file__), "HDDCAT/catalog.py")
        entries.append("HDDCAT/catalog.py")

        # the assembled (and signed) bundle, permissions preserved
        for dirpath, _dirnames, filenames in os.walk(app_dir):
            for name in sorted(filenames):
                full = os.path.join(dirpath, name)
                rel = os.path.relpath(full, staging)
                arc = "HDDCAT/" + rel.replace(os.sep, "/")
                zi = zipfile.ZipInfo(arc, date_time=now)
                zi.compress_type = zipfile.ZIP_DEFLATED
                zi.external_attr = (os.stat(full).st_mode & 0xFFFF) << 16
                with open(full, "rb") as f:
                    zf.writestr(zi, f.read())
                entries.append(arc)
        shutil.rmtree(staging, ignore_errors=True)

        zi = zipfile.ZipInfo("HDDCAT/README.md", date_time=now)
        zi.compress_type = zipfile.ZIP_DEFLATED
        zf.writestr(zi, _DIST_README)
        entries.append("HDDCAT/README.md")

        zi = zipfile.ZipInfo("HDDCAT/LICENSE", date_time=now)
        zi.compress_type = zipfile.ZIP_DEFLATED
        zf.writestr(zi, _DIST_LICENSE)
        entries.append("HDDCAT/LICENSE")

    size = os.path.getsize(zip_path)
    print(f"wrote {zip_path} ({human_size(size)})")
    print("  แอป: " + ("หน้าต่างของตัวเอง (native shell"
                       + (", เซ็น ad-hoc แล้ว)" if signed else ", ยังไม่ได้เซ็น)")
                       if shell_bytes else "เปิดผ่านเบราว์เซอร์ (fallback launcher)"))
    for e in entries:
        print(f"  {e}")


def files_in_folder(conn, drive, folder, limit=1000):
    """Files inside one Library row's bucket (web UI drill-down). Prefix-matches relpath
    with substr() - no LIKE, so %/_ in folder names can't break the match."""
    sep = os.sep
    if folder == "(root)":
        rows = conn.execute(
            "SELECT relpath, filename, ext, size, mtime FROM files "
            "WHERE drive_label=? AND depth1='' ORDER BY relpath LIMIT ?",
            (drive, limit)).fetchall()
    elif folder.endswith(sep + "(loose files)"):
        prefix = folder[:-len("(loose files)")]
        rows = conn.execute(
            "SELECT relpath, filename, ext, size, mtime FROM files "
            "WHERE drive_label=? AND substr(relpath,1,?)=? AND instr(substr(relpath,?),?)=0 "
            "ORDER BY relpath LIMIT ?",
            (drive, len(prefix), prefix, len(prefix) + 1, sep, limit)).fetchall()
    else:
        prefix = folder + sep
        rows = conn.execute(
            "SELECT relpath, filename, ext, size, mtime FROM files "
            "WHERE drive_label=? AND substr(relpath,1,?)=? ORDER BY relpath LIMIT ?",
            (drive, len(prefix), prefix, limit)).fetchall()
    return [{"relpath": r, "filename": fn, "ext": e, "size": s,
             "size_human": human_size(s),
             "mdate": time.strftime("%Y-%m-%d", time.localtime(mt))}
            for r, fn, e, s, mt in rows]


def cmd_export_obsidian(args):
    conn = get_conn(args.db)
    vault = args.vault_folder
    os.makedirs(vault, exist_ok=True)
    drives = conn.execute(
        "SELECT drive_label, total_bytes, free_bytes, last_scanned FROM drives ORDER BY drive_label"
    ).fetchall()
    for label, total_bytes, free_bytes, last_scanned in drives:
        n, s = conn.execute(
            "SELECT COUNT(*), COALESCE(SUM(size),0) FROM files WHERE drive_label=?", (label,)
        ).fetchone()
        scanned_date = time.strftime("%Y-%m-%d", time.localtime(last_scanned))
        folders = conn.execute(
            "SELECT depth1, COUNT(*), SUM(size) FROM files WHERE drive_label=? AND depth1 != '' "
            "GROUP BY depth1 ORDER BY 3 DESC",
            (label,)
        ).fetchall()
        safe_label = re.sub(r'[\\/:*?"<>|]', '-', label)
        path = os.path.join(vault, f"HDD - {safe_label}.md")
        with open(path, "w", encoding="utf-8") as f:
            f.write("---\n")
            f.write("type: hdd-catalog\n")
            f.write(f"drive_label: {label}\n")
            f.write(f"scanned: {scanned_date}\n")
            f.write(f"total_files: {n}\n")
            f.write(f"total_size_bytes: {s}\n")
            if total_bytes:
                f.write(f"disk_total_bytes: {total_bytes}\n")
                f.write(f"disk_free_bytes: {free_bytes}\n")
            f.write("---\n\n")
            f.write(f"# {label}\n\n")
            f.write(f"- Scanned: {scanned_date}\n")
            f.write(f"- Files cataloged: {n} ({human_size(s)})\n")
            if total_bytes:
                f.write(f"- Disk: {human_size(total_bytes)} total, {human_size(free_bytes)} free\n")
            f.write("\n## Top-level folders\n\n")
            f.write("| Folder | Files | Size |\n|---|---|---|\n")
            for depth1, cnt, size in folders:
                f.write(f"| {depth1} | {cnt} | {human_size(size)} |\n")
        print(f"wrote {path}")
    print(f"\nExported {len(drives)} drive notes to {vault}")


# ---------------------------------------------------------------------------
# serve: local web UI  (stdlib http.server only - binds 127.0.0.1, never exposed)
# Design tokens taken from the Flowbit template (:root vars) - override any of
# them by dropping a theme.css next to catalog.py (loaded after built-in styles).
# ---------------------------------------------------------------------------

_JOBS_LOCK = threading.Lock()
_JOBS = {"scan": {"status": "idle"}, "dedup": {"status": "idle"}, "update": {"status": "idle"}}


def _jobs_snapshot():
    with _JOBS_LOCK:
        return json.loads(json.dumps(_JOBS, ensure_ascii=False))


def _start_scan_job(db_path, path, label):
    with _JOBS_LOCK:
        if _JOBS["scan"].get("status") == "running":
            return False, "มี scan กำลังทำงานอยู่ - รอให้เสร็จก่อน"
        _JOBS["scan"] = {"status": "running", "path": path, "label": label,
                         "count": 0, "started": time.time()}

    def progress(c):
        with _JOBS_LOCK:
            _JOBS["scan"]["count"] = c

    def run():
        try:
            res = scan_drive(db_path, path, label, progress=progress)
            res["bytes_human"] = human_size(res["bytes"])
            if res["disk_total"]:
                res["disk_total_human"] = human_size(res["disk_total"])
                res["disk_free_human"] = human_size(res["disk_free"])
                res["pct_free"] = round(res["disk_free"] / res["disk_total"] * 100)
            with _JOBS_LOCK:
                _JOBS["scan"] = {"status": "done", "path": path, "label": label, **res}
        except Exception as e:
            with _JOBS_LOCK:
                _JOBS["scan"] = {"status": "error", "path": path, "label": label,
                                 "error": str(e)}

    threading.Thread(target=run, daemon=True).start()
    return True, None


def _start_dedup_job(db_path, min_size):
    with _JOBS_LOCK:
        if _JOBS["dedup"].get("status") == "running":
            return False, "dedup กำลังทำงานอยู่ - รอให้เสร็จก่อน"
        _JOBS["dedup"] = {"status": "running", "min_size": min_size, "started": time.time()}

    def run():
        try:
            conn = get_conn(db_path)
            groups, total_waste, ngroups = build_dedup(conn, min_size=min_size, max_groups=300)
            conn.close()
            with _JOBS_LOCK:
                _JOBS["dedup"] = {"status": "done", "min_size": min_size,
                                  "groups": groups, "group_count": ngroups,
                                  "total_waste": total_waste,
                                  "total_waste_human": human_size(total_waste)}
        except Exception as e:
            with _JOBS_LOCK:
                _JOBS["dedup"] = {"status": "error", "error": str(e)}

    threading.Thread(target=run, daemon=True).start()
    return True, None


# ---------------------------------------------------------------------------
# update check + self-update (.app only) - server-side, stdlib only.
# Settings live in update_check.json next to catalog.db (CWD) so the CLI and
# the .app (which cd's into ~/HDDCAT) both get one shared, user-visible file.
# ---------------------------------------------------------------------------

_UPDATE_URL = "https://hddcat.tnmlab.dev/version.json"
_UPDATE_SETTINGS_FILE = "update_check.json"
_update_state = {"checked_at": 0, "latest": None, "url": None, "notes": ""}


def _version_tuple(v):
    try:
        return tuple(int(x) for x in str(v).strip().split("."))
    except (ValueError, AttributeError):
        return (0,)


def _is_newer(latest, current):
    return _version_tuple(latest) > _version_tuple(current)


def _load_update_settings():
    path = os.path.join(os.getcwd(), _UPDATE_SETTINGS_FILE)
    if not os.path.isfile(path):
        settings = {"enabled": True}
        try:
            with open(path, "w", encoding="utf-8") as f:
                json.dump(settings, f, ensure_ascii=False, indent=2)
        except OSError:
            pass
        return settings
    try:
        with open(path, encoding="utf-8") as f:
            settings = json.load(f)
        if not isinstance(settings, dict) or "enabled" not in settings:
            return {"enabled": True}
        return settings
    except (OSError, ValueError):
        return {"enabled": True}


def _save_update_settings(settings):
    path = os.path.join(os.getcwd(), _UPDATE_SETTINGS_FILE)
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(settings, f, ensure_ascii=False, indent=2)
    except OSError:
        pass


def check_update(force=False):
    """Check hddcat.tnmlab.dev/version.json for a newer release. Never raises -
    on any failure the previous cached state is left untouched. Respects the
    update_check.json 'enabled' toggle unless force=True."""
    settings = _load_update_settings()
    enabled = bool(settings.get("enabled", True))
    if not enabled and not force:
        st = dict(_update_state)
        st["enabled"] = enabled
        return st
    now = time.time()
    if not force and (now - _update_state["checked_at"] < 21600):
        st = dict(_update_state)
        st["enabled"] = enabled
        return st
    try:
        req = urllib.request.Request(_UPDATE_URL,
                                      headers={"User-Agent": f"HDDCAT/{__version__}"})
        with urllib.request.urlopen(req, timeout=4) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        latest = str(data.get("version") or "").strip()
        if latest:
            _update_state["checked_at"] = now
            _update_state["latest"] = latest
            _update_state["url"] = data.get("url")
            _update_state["notes"] = data.get("notes") or ""
    except Exception:
        pass  # offline / DNS / timeout / bad json - keep old state, never raise
    st = dict(_update_state)
    st["enabled"] = enabled
    return st


def _start_update_job():
    this_file = os.path.abspath(__file__)
    if "/Contents/Resources/" not in this_file:
        return False, ("อัปเดตอัตโนมัติได้เฉพาะเวอร์ชัน .app "
                        "(สาย CLI ใช้ git pull/โหลด zip เอง)")
    with _JOBS_LOCK:
        if _JOBS.get("update", {}).get("status") == "running":
            return False, "กำลังอัปเดตอยู่ - รอให้เสร็จก่อน"
        _JOBS["update"] = {"status": "running", "started": time.time()}

    def run():
        old_backup = None
        bundle_root = None
        tmp_zip = None
        tmp_extract = None
        try:
            st = check_update(force=True)
            latest = st.get("latest")
            url = st.get("url")
            if not latest or not url or not _is_newer(latest, __version__):
                raise RuntimeError("ไม่มีเวอร์ชันใหม่ให้อัปเดต")

            resources_dir = os.path.dirname(this_file)     # .../Contents/Resources
            contents_dir = os.path.dirname(resources_dir)  # .../Contents
            bundle_root = os.path.dirname(contents_dir)    # .../HDDCAT.app

            fd, tmp_zip = tempfile.mkstemp(suffix=".zip", prefix="hddcat-update-")
            os.close(fd)
            req = urllib.request.Request(url, headers={"User-Agent": f"HDDCAT/{__version__}"})
            with urllib.request.urlopen(req, timeout=30) as resp, open(tmp_zip, "wb") as out:
                shutil.copyfileobj(resp, out)

            tmp_extract = tempfile.mkdtemp(prefix="hddcat-update-")
            with zipfile.ZipFile(tmp_zip) as zf:
                zf.extractall(tmp_extract)

            new_app_path = os.path.join(tmp_extract, "HDDCAT", "HDDCAT.app")
            new_catalog = os.path.join(new_app_path, "Contents", "Resources", "catalog.py")
            if not os.path.isfile(new_catalog):
                raise RuntimeError("ไฟล์ zip ใหม่ไม่มี HDDCAT.app ที่ถูกต้อง")

            # zipfile.extractall drops permission bits, so the extracted
            # executable comes out 0644 and macOS refuses to launch the app.
            # Put the exec bit back before swapping the bundle in.
            new_exe = os.path.join(new_app_path, "Contents", "MacOS", "HDDCAT")
            if not os.path.isfile(new_exe):
                raise RuntimeError("ไฟล์ zip ใหม่ไม่มีไฟล์รันของแอป")
            os.chmod(new_exe, 0o755)

            ts = time.strftime("%Y%m%d%H%M%S")
            old_backup = bundle_root + ".old-" + ts
            shutil.move(bundle_root, old_backup)
            try:
                shutil.move(new_app_path, bundle_root)
            except Exception:
                if os.path.isdir(old_backup) and not os.path.isdir(bundle_root):
                    shutil.move(old_backup, bundle_root)
                    old_backup = None
                raise

            try:
                shutil.rmtree(old_backup)  # best-effort - keep the backup if this fails
            except Exception:
                pass

            with _JOBS_LOCK:
                _JOBS["update"] = {"status": "done", "version": latest,
                                    "message": f"อัปเดตเป็น v{latest} แล้ว"}
        except Exception as e:
            try:
                if old_backup and os.path.isdir(old_backup) and bundle_root \
                        and not os.path.isdir(bundle_root):
                    shutil.move(old_backup, bundle_root)
            except Exception:
                pass
            with _JOBS_LOCK:
                _JOBS["update"] = {"status": "error", "error": str(e)}
        finally:
            try:
                if tmp_zip and os.path.isfile(tmp_zip):
                    os.remove(tmp_zip)
            except Exception:
                pass
            try:
                if tmp_extract and os.path.isdir(tmp_extract):
                    shutil.rmtree(tmp_extract)
            except Exception:
                pass

    threading.Thread(target=run, daemon=True).start()
    return True, None


# Home hero photo (our own render). Embedded because of the one-file rule:
# build-dist and plain CLI users only ever get catalog.py.
HERO_JPG_B64 = """
/9j/4AAQSkZJRgABAQABLAEsAAD/4QCARXhpZgAATU0AKgAAAAgABAEaAAUAAAABAAAAPgEbAAUAAAABAAAARgEoAAMAAAABAAIA
AIdpAAQAAAABAAAATgAAAAAAAAEsAAAAAQAAASwAAAABAAOgAQADAAAAAQABAACgAgAEAAAAAQAABEygAwAEAAAAAQAAAeQAAAAA
/8AAEQgB5ARMAwEiAAIRAQMRAf/EAB8AAAEFAQEBAQEBAAAAAAAAAAABAgMEBQYHCAkKC//EALUQAAIBAwMCBAMFBQQEAAABfQEC
AwAEEQUSITFBBhNRYQcicRQygZGhCCNCscEVUtHwJDNicoIJChYXGBkaJSYnKCkqNDU2Nzg5OkNERUZHSElKU1RVVldYWVpjZGVm
Z2hpanN0dXZ3eHl6g4SFhoeIiYqSk5SVlpeYmZqio6Slpqeoqaqys7S1tre4ubrCw8TFxsfIycrS09TV1tfY2drh4uPk5ebn6Onq
8fLz9PX29/j5+v/EAB8BAAMBAQEBAQEBAQEAAAAAAAABAgMEBQYHCAkKC//EALURAAIBAgQEAwQHBQQEAAECdwABAgMRBAUhMQYS
QVEHYXETIjKBCBRCkaGxwQkjM1LwFWJy0QoWJDThJfEXGBkaJicoKSo1Njc4OTpDREVGR0hJSlNUVVZXWFlaY2RlZmdoaWpzdHV2
d3h5eoKDhIWGh4iJipKTlJWWl5iZmqKjpKWmp6ipqrKztLW2t7i5usLDxMXGx8jJytLT1NXW19jZ2uLj5OXm5+jp6vLz9PX29/j5
+v/bAEMABAQEBAQEBgQEBgkGBgYJDAkJCQkMDwwMDAwMDxIPDw8PDw8SEhISEhISEhUVFRUVFRkZGRkZHBwcHBwcHBwcHP/bAEMB
BAUFBwcHDAcHDB0UEBQdHR0dHR0dHR0dHR0dHR0dHR0dHR0dHR0dHR0dHR0dHR0dHR0dHR0dHR0dHR0dHR0dHf/dAAQARf/aAAwD
AQACEQMRAD8A+3adRS15Z3ABSiilxVAFFFLigBKXij2ooAKWiigApfpQKUUCEx60tFLTHcSlo6UtBIUtJS0wEpaKWgAFFFAxTQC0
lL70UxBiilooEFFFFK47hRTqSmIKWiigAoo5paACgUc0tABRRRQAUUUUALSUUtBIlFLSUAFLRRzQAUUlLQAcUUGigBKKXrSUAFLS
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
2UdScc4/KtL7HFb8SLsb+6fvfiO34199lmGejZ7OHovdnU/DLwiPF3iWGyugRZ24865I7op4Uf7xwPzr7knv7eyiWGEKiRgKqqMA
AcAAewr5q+ECrp+n6vqSLt8x44h3OFBZv/QhW54g8aLa7izZwcADufSvDzf2uMzD6uvhifZ4LCJ0/aPY9Zk1lJHxnNSpfo/RutfM
qfENxLh4ztHcnP8AKu/0nxVbXqqUkGT2Jr0Hw9KME7Hb7myZ7J5ocdc/5xWnY6zqWmn/AEWU7P7jcr+XauBstTD4+bNI99Nrd2+l
WMhhtoQPtU6/eGekaH+8e/pXjzy2SbUlojCpQhUVprQ9n0r4gaRfTtZXQ8qWPhnTLRA+hbsfau2Rop4xLA6yIwyCpyK8EihtLeBL
W0QRRJ91R/M+pPcmnW99f6dJ5tjM0Z9AflP1FeVPLoyf7p29T57EZNGXvUXbyZ7oy44qu1cFYeOySI9Wh25/5aRjj8V/wrtLW9tN
QjEtnMsy/wCyen1HUVw1MPUpfGj56vg61F+/EeRzUbjAzVkqagZcdaUWcpVNRO3rUzr1qBhXRECEsajYnNPIpNv6VstC0iHBNOyk
al5CFVeSTTLm5t7KPzJzz2XufpXnuteIGkJUnAH3UHQe59TXTRoTrO0UexgsuniHfaPc29Z8TCGMrbKTH0JXAY/QHtXmOo6+lyjG
NsIMgjoQfQ+9ZGp6qSzMzZNec6tqjM/mwn94vX0Yeh/pX3WWZIlZtan2tHDUqEeWCN7UtYVMjOTXDXl7JOxLGq0ly03zE5Dc1Wcj
Br7zD4WFJaIc6jexA5IfPTI5/Cs+abHHU064uVGQpxjqa5i7v9+Y4unr616FrK7PNr4hQWpee9tklHn5df4gpwfwNMa78L4+eznJ
/wCuoH/stYItLmY/Ip/lV6LQLmX/AF0yxA/U/wAq8rFz02Pn61eU9Wiy114SwS1hM31mP9FrPfUfDcMvmQacW5yA7sw/pXTWfhjS
Bn7UZrrPA2kRgHP4mumt/D2hQMskelxSk4x5hZhxx0JxzgmvgcwlrojyKk7nmUvi3UnQ22nQx2yHjESAE/lzUMHhXxt4is5tTtdP
ubm3gOHlxhQSM98ZOOeM19CWSWUUSm3021jA64hXB9PeppdQkjsH0+TToXtpH3tGN6jeBjIw2AcHrXxtdyZyNJnyReaVqdmGNzA8
YBwePTrWMXYc5NfVFxa+GL8xw3dpNa+UMKUbeoH0ODj8a4rxN8LEmtm1bQGEq9SqH5D+fKN7Hg+teRWptaowcOx4PJIWxyTj1rtf
hx4HvfiL4rtPDNpMsAly8szkYjiXlm579gO5IrOi8Ohba5ub9nhNuCPKx85YdsHpXX/CSTytevJEJX/Q2H5ulec0+oQjdpM+hr39
lfxHpAaXw9ew6tD3glIBPurLyrehFcbdjWfCyL4Z+IGnT3GjyEIFuFzPbk9436Mo68cEdga6yDWr61OYLmRD7MRVy+8Talqtg+ma
pcvd2snBjlJcfUZzgj2rKSZ2extsz5t8cfD+bw5s1fR5ft+i3PMNxH8y/QkdMe/SvPY324NfTemXsfhKeWxuozfeHr5ttxbtyUJ4
3p6MP16GsPxN8N/D2h3iXLGWfSdSXzLO8gcADP8ACwII/wA4rO5yTpvoeO2OtXVkf9HlaMenVT9QeK66z8YxMQt7ED23xHB/75P9
DUd78P2TMljdrJH1G8YP6Vyd3oOpWrEGMSAf3Tmhq5FpRPU49W065hc206ltpO1vlP5H+lcdLIC0gJ+6eeelcTI0sURjUMrc5Vh0
+lU7eXasgY5z0rNwG5HYSXVvFy7qPxqrJq1qmdgL8fSuXuZfMI/2QAKh8wChRRJ0EmrysMRqq/XmqEl3dSDDSHHoOKoBwacBIxwo
qrIQ7Y8rbdpkPoMn+VSrBOCAqrHn1xn+pp0Vvd5yimtCO11ID5IyPoKTC4kWj3lxlwS4HQ8KM/8AAv8ACtmx8LRuwGoX6QeyLuP5
5FZS2Gpu3+rY1eg0TUXYN9nyRyCBSGjt7fwp4ITbHd6q8cjdPNBQH6ZGP1rttM8FGyAn8P6wIw4yGUA5H1xXmUXh3Wb4qJbdptvQ
PkgfTNeg6Novi+BUSCHZGo4HQY9qylfuaxtfY6CTRfGTKQby2ux/01jVifzrJm8GardE/bdD0+49SihD+a4r1bQtI12Tat7ECK9L
s/DS7QWG0+1Yc9mdKhdHyt/wqvTrrP2jRZrYnvBMT+jZp6fBDS5Pniub21Po8ayD9MV9iQaAiDhjWgmjgH1zT533D2aPhe9+Bmpx
ktYatA+e0yPGfzwRWYvwv+JGnZWzS3vY+6JPGwP/AAFiK++LmxsrdN100cQ9XIX+ZrjdQ1TwjbBvMkE5HXy03D8yAP1o9q11E6MT
5M0/TPHmgMTJpF3Bu+9EUMsLjvgrnH4/nVDVNN0fxQkjWifYtSjzvixhsj1U9R7dRXv+pePfDdoxWyi2OD/z1Of++Y8mvFvFdtce
KdQbXNOFyl+ANh2BIzg92bDE+/NWqt9zOVO2x4TqNtqOlzmC7THow+630P8ATrVJbh88j8jXusDW3iISaPrEAg1VOHhk+VZcd1PZ
/QjrXnOueHIbCdki3wYOAkvTPpnsfrW6ZztHMxXDA8M6n2NbdpreqW2PIu3A9CTj9a510aJyjjaw6g1MrrjNNknq+l/EbxHpsSiQ
iSAcDcvy/QH/AAr698DftSaBfJBp/i22Ni6qqfaYsuhwMZZfvD8M180/CK6tb3SNU0m7jSZEdJQjqGGGBU9fwr2Kx/Z78O+OvDUm
p+HrltK1eCZ0KnL279GXK9V4PVT+FcblHmaaOyMZcqaZ9raZq2m61ZpqOk3Md3bSjKyRMGU/l39qvivy9t9Q+J/wE8QrDdo9qGb7
py9rcqPQ9G/Rh7V91fDD4veHfiXYhbVha6rEuZrNjyPVkJ+8v6jv61LjbU0jO+jPWaTFOxRiosaDcUlOxRRYBtJTsUYFFgGc0c04
gUEUgG0U7mkxQA2kp1FAH//W+7xRmlApcVxnTcSkp2KKAuJRS1Wu7mGytpbu4bbFEpZj7CkFzP1vXLHQbF76+cKqgkAnGcf09TXx
F4j8WeNfjZ4kfwt4MU/Zoz+9myViiTP3mPb6dTWr8RfEGv8AxM8YW/w+8NMUmuW/fv8AwwRKcsSR2UdfVvwr6s8CeB9D8AaFFoei
RBQoBmmI/eTSY5dz39h0AppjfkeffDz4AeDvBCx317ENY1fgvdXIDKrd/LQ8KPfrVv4peMNQ8NzW+n2sv2ZJoWl3jqxBxsHp/wDX
r2wGvC/jlYLJp+laoVBFvcGNvo4/xFJ2tcUd7Hmuh6zb63bm8Lu9yOJRKcup989vTFdAJM9TXlU9rcWMy6npz7ZB19GH91vUV2Wk
azBq8BZf3c8fEkZ6qf8AD0Na7q6DVaM6cMpqZWBHqKzN+zlmAHqaYl+dzgKCEyCRyQewxSuM6vS71dPvEumhSZRwUcZyPb3968m+
P2vW+oC8msW3Rx28FqO2C26Vxj15Ga9Bs53nz8pAB5JG0/gK+fviBL9ruGts5+16sY/qE2Rf0qGuorn134M8Pz+FfBmg29uABFaQ
iQhRuV3XczZOeCzY6cV2V/r2l2mjT3urOFhjXEmeAxPQLnrmtSTUtKtdGN+8qiyijwW7YUYxj17Yr8+viP461bxprUPg3wpG0zzy
mKKOIYLbmOB+XUk/oK5fZ3loVz+7qQePviJrnjrWI/BngiGR4y5SKKLJLHuT6+7GvoL4R/DPw38OLK21jUNl/rt58rXL48uAnqkZ
P5FsZJ6cV0vwc+EunfDjQxd6gsY8QXS5uJ3KsYwf+WcfOAPU9zXo11/wjdjJ/auo3cJMf3WkZQinuQBgZ9zzRN2XLAqNm7yOgu7S
3vYtso57HjI+lcdbWOuDEO5oJYpWAlO1gY+20Ecce1cT4g+Pvw50QtH/AGotxIvG2EFv1rxrWP2q9DUldNhmI7EKM/mxwPyrFU5y
eiL5ordn1xNpQ1LTktdVZZLhAcTIMEH1/wARXld5ayWVzJbSkFozjK8gjsRXyxe/tO3Fyx8nTpbg9vNnbH/fKACseT4/+NL7MWl6
RBGT02xvIf1zXdTpzW5hKpE+sJJCvB79K888Z+J/7ItGSM/vpOg9B618heJtb8d6pdNqut/aoix+UlWjVfQKOABWDbeKtYimiku5
WvIomB8qZiykDqueuD0NaSptrRkquk9Sfx7Pd3WqN5+SF4XPcnkmsASQ2dssCEZ6se5J/wAK9q+NKW15p+ga7bWkdq13Zp5giG1d
wJGcDjsK+dyc81cIXjYicmpNlmW43HjNVGkY0E0lbKKRi5NiE560nGaQ03Bp6CuyXzCB1rtfCej694t1a20Dw/bNdXlzwqqcDA6s
xPAA7k1wWK/SP9mfxX4Xn8DL9l0iG11fS8WdxcIqq06nLoxfGec4I56VjVslexvTu3a5y/hD4RWXgk3A8d+RreoyxqYtLt34jbcG
DSynAA46DqPWqfjXwB4w8dzpJItjpdvEf3VrZJHGqj/aYfM5x3J/CuC+KWr6kvjvX5RM6M1z0DZwpAwAeOAOledDXNXB+W7kA/3j
WKpxavY29u1pc79v2evFjZ2XOf8AgQ/xpjfs4+MW48zdn/aH+NcINd1odLyXr/fb/GnjxBro6Xs3/fbf41SppEus2dl/wzT4uY/O
M/8AAl/xq3F+zV4hT78TN9GX/GuC/wCEi18D/j9n/wC/jf41E3iXxEG2i8nP/bVv8a0SZm5LsesRfs5awgybVif95f8AGtKH9n/V
I+tkxx/tL/jXjH/CReKB/wAvN0Mdfnek/wCEo8TJjN5cDd0zI4p6i5o9j6EtfgdfxH5rBvzX/Gt63+D91HjOnP09v8a+YU8W+Kjk
pqFwBnvK3+NSjxl4wXkalcf9/m/xosw5o9j6tT4T9BNpcjAdhinSfCWwKkvorHj0BA/WvlhPHnjRP+Ypcj/tq1XY/iN40jDAatcA
Ed5GPvSsx88ex73e/Cvw9GT5+lqnruwM/rXj/inS/hdoxdLqKNpRn93AdzfmDgV5reeLPENxFLdy38zSsxUneeh7V5/cyyTMWkYk
n1rWMWZyqLZItazeaS0//EngeGEfwyNuz/hWKJ8k9qR0ZjtUZJ7DrVyPQtYlTzBauqH+JxsH/j2K0RmOQoU3bwG9K9w+DzX+mXOp
6zZ2Et/Mtm6IIiFEat952ZsADHQdTXlXhrwdrfiHW4NF0ySH7RMTks4KoqjLMxGeAK+xvDGmaf4Q0OHw/pzNcmVgt1dbceaxPp/D
GOnPoM1qnc3pw1ufHuqO7X8zyKQcszqxGfmPbHX8K6rwp4n/ALJf7PdqJ7WU52vnBPrkcow7MMH14r1H4jeCtAltJtVtd0EykMdn
K89eD2+lfNm97d2jPzIDgiuyL6jd4yufUN1caPrkKRSFdRUgbVuG8u5T2juOjeyv+ZrgtW8IwPI40eZjMgJ+z3A8qdfbBwrj/dNe
faZrj26eS7loG4DDlk/xHsa6aHxTqVnJGup7dQsGOUDE8D1Rh8yED3xXt4VHXCcXuYtte3ml3gMitHPGRy2QeOx7/Q9RXp2m3+je
I7u2bUVCzB1EjZ2+YvcOemfRu/es/wAQQWetaMms6fex3cEJ/eRzbVu4c8bc/wDLRfTriuU0zT7n5rm2kQLHgFifX2wfx4r7TANt
aHqUW07LY9r8OeJNHt9R1jTtPiMenSqpjAPzMEOC3XryCPauM8Ryxm7byZzNGo+VsY688j1HSssadqNkovLcCdUOPMiYEYxggrw2
D2yKqzSLcJuU/nXoxwMIVniIu97H1WDxK9j7J7meHGav291Lbtvhcofasd32NhuKnjcHoc19ZhK9NxUWcspNM9E07xpf26mKdiVI
xuHUV6HoHi/T4LKOytmK8l3LdXc9WJ/l7V4ADxUsbsh3ISp9q6K2WYfELVWNYYuSVpbH1hba4HwQ4I/zituHUlkA5zXypp/iK/si
Bu3KOxr0HS/GME+Fkby2/SvnMXkDjrFXO+FaE9j3dGjlH1qe3M1rIJrWRonH8SnBrg9P1lJACHBB71vT69bWNo9zM2QvAUdWPZR7
18tWwU4vktoEo83u2uekxfEAaXGia2BIrHapQfvGPso+8fpXe2Wp6fqaBrSUFiMlG4cfUGvn/TLUo39panhtQmGcHkQIeiL6HH3j
+FaZdlIkiYhh0YEg14NbLKUn+70f4Hi4jKaU9aej/A9ykXFUyMnpXm9j4t1K1xHdYuYxx83DD8f8a7G08S6RcqC7NG391hn9RXl1
MJWpfEr+h4FbLa9J/Df0NQRk9qydS1SGxQxxkNMPyX6/4VT1XxJCsZjtG2rjl/4j9BXleqawZMjO1PTufc124PAVK0lzLQ9PAZW5
NVK33E2r+ILpJHknxIh6yJnIH+6e30riNS1iMRl0cEMMgjkGs3U9bVTtVq87u7tvPOw4ikP3ewb29jX6Vl2VRildWPq+aMFZKxo6
jqskzEIeDWCSWO481IFyeRTXZIxzyT0Hc19ZTjGC5Yo55TbIBtjRtxwFJ/Xmsi9vFRSWOF9O5pmoagkQOTlyThRXKTTSTvuc5z2r
rjE4K+JUVZbklzdSXDEE7V9KbEIx0UsaZHbu56V1OiQR213HPPF5qL1X+vpxVPROTR5NpP3pFvStK1K5USRxCJD/ABNhf1auti8J
3k6ZFxA7DqDMufyzWrbabbXtyL8JPKrj5Y5Y9yD3GGXj612Nhe29hsmyqgYIT93bp6jcE3SGvj8yzGaVoI5Ksr7nk0mn3lhIFmR4
y33SwIB7ccYP4VdT7WV+d/MJxxn/AOvXp2ofafF14s0xmu2jBWOK0gYouf8AabHtk1f074V+L7wgrYfZk9ZnVf05P6V8DjMfC16j
SZ49SDueawfa4hvIYjvkmra3TyACVNvYE17/AKd8F77YDqN9FH6iNC5/M4H6V0A+FHhPT4XutUmlmihUvIzsI0AHJJ29vxr5Ktml
BN9fQSps+W3soZgMYIwemd1SWX2zTLhpbQEhv9YGGVcHqGHcV9f6N4b8A31mx0W1tLqGRdrPGQ5wR65JBry3xX8NLrRna+07dc2G
d2P4o/ZvUe/51wrMYTbi0EqVjxHXvBGn+LrOS90Zfs17GpZ4B1GP7v8AeXjp1HavFvDuk3/hrxBexX8JiL2+UI+64LjlT3H8q+vv
JuPD+gtrWnWRu55Nqqy8hd3BzjptPb+lYWleG31TQng8QILq4+Z5jEpJjaRsqEKg4x+FYTmmTya3R4j9uZj1xSTS31xC0GngtcyY
CKOpJ7DPf0q14w8OXfhF5LpibvT0fYbiPDbDx8sgHQ+/T6dK4q38R6cxBjuMHPGeMVz3ZDm1ozq57fUrOA22uWr20rf8sps7tvYk
HkZ7Zre8I6xa3lvN8PPELbrC/BNnK3/LKXtz2GcZ/OuIk1RL9vMkuBK4/iZsn8zVO6haZQYmxKh3I2ejDms22LmRPex6n4a1W40P
UsiSBsZ7MvZh9aguovtK+ZG2DXpGrRJ8Q/BieI1UDWdHAgul/icDox+vT615RaXLRYRjwRkH60m+wmZVwrI226iDr7ii203w/IQZ
LcZ+rAfzrrGgiuk5AOaxLrSWQ7oeO9HtCWjatdM8OlAn2OIj3Ufz61Yfwj4XuxzbCP3RiK5GKW4gbDZFbltqUikZNS5FqS6ost8O
dDfmCaWP0BIb+lW7T4fWEThjL5o9Dwf61Yt9T9TWzDfgjg1HOyuWLO48M+F/hzDtGrxzoe5Chx+hz+le56RonwXdVVLiNT6Sxlf5
jFfNMN3noa2ra6J6Eipc2XyRPq2H4ffC7UVH2VrOXP8AdZM/lT3+CvhKQ7reJVz/AHTXzVDckEGty11i9tmBguJYv91mH8qXOh+z
fQ94X4PabAP3BxjpnFO/4Vw9t/qwrY6V5haeOvEtuRs1CYj0dt38811Np8TvES4ErRyj/aQf0xS54FckzopPDUtijSzIFRASzE4A
A7k1x154w8Paep/fGXb12jC/99NgVS8deN9Y1zQ5bLatvAwzIY87nAHTJ7Zr52/s6ydvMula5f8AvTMZP0PH6Vg2m9DTVLU9fvfj
BYo5i02NZH9FDTNn/gAA/WuXvfiN4sv8rbQyQo3d3WEY/wB1Mt+ZrmkMcahY1CKOyjA/IUBwfcmpFcdNNrt8d95fiMn/AJ5Jlv8A
vqQsf0FVv7KspBm8eW5P/TV2Yf8AfPA/Sp9xPf8AGmkiNCAc/wBKV2MW3sbSMAW8Kxr/ALKgf0rRW0THJ+tZ8U6qoJPHv+tT/bUy
AG6VF2NWOZ8W+HrHULG6v5C0Vzp1rLcxTR8NmJSwU+qk/l2rzrSdYtPGFn/ZmqbRqAXbHI3AlA7Mezehr1HxNdrF4f1uYnANhMgz
/t7VH/oVfJsE7W8qyRnBU54P8q7qF3HU4q9kze1nSZtMuGtrxWMYOFf+Jcfwn/PPasVoJIQJMh4z0Zen4+h+tey6Xf2HjexGm6iV
XUlUKjt0mUdmPZh2Ned6lpF3oN0YpMmJiQCR6fwsPX/Iro8jB9zrvhFemDxLJaE/LdQMuPdfmH8q/QL4L3ZD6pprekcq/hlT/Svz
r8HG1tfE2nahC4iCTLvRjxtPB2n6Hoa+9fhlOtn4xiUfcvI3jz2Py7hj8RXFWXv3O2i/cPe/EfhbQvFuly6N4htEvLWUH5XHKn+8
rdVYdiK/Pz4kfCzxJ8E9dg8TeGrqZ9L80G2u1P7yF+0cuPbgHow4PNfpKcCsrWdJ0/XtLudG1aBbmzu0McsbjIIP8iOoPY01K2gS
jfU8m+DfxesfiTpZs73Zb67Zpm4hHAkUf8tUHp/eHY+2K9pyK/L7x74S8TfAvxzBfaRcSLbbzNp92P4lB5jftkdGHcc198fDH4ia
X8SfDcWs2ZWK6jxHeW+eYpf6q3VTRJdUEJdGek5FJkU3g96TArK5qP3Ck3LTMA96Nq+tFwHbgaMik2jNG1aBXDcKTcKNoo2CgYbh
60m4UbRRsFAH/9f7yop1Fcdje43FLS0U7CExXjnxg8VRaFpP2TeFcxm4b/gJxGP++st/wGvY6+Ffjjqc2v8Ajybw5A2TJPbWKgf7
QXP6u1A0evfs8+C/7P0CfxxqSZ1PxExkVm+8lsD+7X/gX3j68V9FbcVDp9lb6Zp9tptqNsNpEkKAcYWNQo/lVr6U2hJkWMVwvxI0
S51/wleWVknmXCbZY17lkOcD3IzXfEU3bUNaFqXU+JLMHy/JnUgjhg3BHsar3Ony2c66hYNslQ8N2P8Ast7Gvonx58Pxqavq+iqE
vFBaSMcCXHcejfzrwqBmDtbTqQeVZW6j2I61zqbps6WlURuaPq1rq8LLtCTx8SxHqD/UHtWyEVAQgA7cV5tqWnXFhcJqFi5R05Vx
/wCgt6g12mg6tFq8J3DyrmLiWPPQ+o9Qa601JXic9mtGb0RJIHavmTUZzfeJvDlux4uNVeU59DcZ/kK+pVCoNzHhRn8q+VZpNP0f
T7XxvqZDG0jdLCE/x3DszGQ+qxg8erfSgUjsPi58SW06xbw5pczFpm3FFPAJ4zj1Pp/WpPh3o+kfDDSv+Eu8WTrDrd6m4BjhraJx
9z1Dt/Fjn+Ed68T8IThry4+JHiSP7TFbO32SJ+RJcAZDHPVUP6/SpdLsNU+KWr3GueJNQWw0aGQmW4lYKGPXZGGOC2O/RRT5eiMn
LW56Vrvx18Q+ILxtJ8B6fJNI3AlZTI59wnIA92rJj+FnxI8XMLnxbrBtlfny2YyOPbYuFH511cPxF+FPgG0/s7w4puWT7xt1yXPq
8rYyfzFcVq/7RGrz5i0LT4bJegklPmP+Qwv86tR7ITn/ADM7LT/2d/DFsBJqVxdXpHJywiX8lyf1q3daD8EPCCkX8Vh5qdUYmeTj
2yxz+FfM+t/EHxdrrMNR1WeRDn5FYon/AHyuBXEtIzsT3Peqt3Ic10R9Q6l8Z/BekgweFvD0cpUYDyRpCv5AFj+leWaz8X/GGqsw
hnj02I/wWiBDj/e615cRxmoSKaRPNc07vWL68l8+7nkuJM53SsX/AJ1kvclsk8ZprnA61Tc81SJsfT/jiQX/AMK/DmrovmC3Qo47
Yzn+tfO00NvPmWz78mPuPp61778Or+28UeCp/BN84ViCYN399R0H1GMe9fP2o6ZqGh6lLY3IMUsDkc8Zx0I+tRDRtG1RXSZQZSPr
TMGrEs6yks2A/fHei3t5bqVYYFLux4ArUwsyDB710Gh+FfEPiWcW2g6bcX8mcYhjLAfUjgVtW3g++ij+0X8ZSPGfT9a7XR/i/wCM
PAVsuj+F9UMFrESRAYkZQScnkjJyfU1k53+E0S/mONj8L6VoWsHTvGkssc9tceRcWVvgTKfeRsoBzz1Nfo5oPw58G/D3RJGivBpm
n4+0Sb3X+6MlpG5Y4HYfSvzH1/xBfeJdcvPEGpFWvL6UzSlBtBc9SAOma37X/hMfH1+lpPd3N8VADNNIzpGg7kk4AA6Cs5wckrs1
pzUXoj074mavoGpeL9VvNCvUu7KaRTFKG+/hVBPOM8g150LiAHHmL/30Kl8beC28NPZ2cO+ffBuaQrjL7juwB2FcLFpk5ceajKpP
cEdvpVxStoyJt31O6E9v1Ei/99CpFkhY4DL+Yri/7JfqucHpwaP7MuV5AP5Gr5UZ8x30URmJEXzFQSQOcAdT9K1LLwzr2pobzTbC
e4iDbd8alhuHJGfavNIk1C23NDuVmUqSPRhgj6HvVq3v9ctohBBdSQopJCgnAz1PSk4voCkup7G+kePixZtKuOe3ktiqV34X8Y33
lm40i5zGNoIhYcHtXma634nHA1SRfox/wq0mu+J8YGrS/wDfZ/wpcrKujfOl3ttNLZzQSJPESWQqQwwASSO3HNUyjjkKTj0Fc7Jc
am8r3D3paWVSrEseQRgg8elZjR3A48wnHoapRZFzr33jOVP5VA7FegP5Vx5ju3YKruzNwACSTn2r0SHwlY+GLSPVviBcSRyuu+DS
ImxcyDqDMefJQ/TcewHWiw1qYemaPq2uJNbabbtMUfLt91EX1dzhVHuTUk2n+F9EbGp3h1W5HWGzO2IH0MpGT/wEfjWf4h8a6nrq
f2fZomm6XH9yytvliUDu3d29WbJNcSW2nk5NWgsdpN4pmjymkW0Gmx9P3S5fHu5y361zl1eXV4265meUn+8xNaVtDodtGsuqTyTS
EZMFuMY9mdu/rgVpLrmnoNmmaRbxejzEyv8AX5jj9KomzPQvgFCf+EtuZSv3bSXB/wCANXu3m3GdpY7D27V5N8Ebma48S3s9yEUJ
ZynCAKANp9BXsMd7ayNt24GSCcenpTUtTrp/Cch42Jbw3ddtoH8xXyfLcmOZhsVvrX2d4usZLvw7dpZwSSuyjARGYnn0Ar5kj+Hn
jO+l3W+iXbZ/vRlB/wCPYrrpS00YTTZzNtf6buAuLQY/iKMQf54/Sta1vdPQmPbI0D9ULDr7cf4V0cXwZ8eznJsEgB/56yov9Sa3
LT4H+LQwNzdWkI9nZiPyWvXwuIcWtAhzLoYMGk6ZeKX0i9eNgPmSdcLnt8wyBn3xUEUupaJdfu38mZeu09vp0II+oNeo2XwZv7WV
Z/7bjjKkHCxFv5kA13Oq/DnQtZt7f7YfKvIhtkntUEQk9Pkyyg+uK+tw2YU420PShNroeO2vi4NHibT7Z51x84LR5I/vKpAP5Vye
oX9/LMXjOwMS2F4GSSenpzX0FbfCTwhHjzTdTkf3pMf+ggVtRfDvwTbjcunK+O8ju38zXsLMaTjyxTOn20mj5kt9Uf8A1d5GGHrW
ki20w3W8m0+h/wAa+lY9B8J2ZwljYx49VQn/AMeya0ktNO8oNaww7DwCiLg4+gq44qK2R108XOKtPU+W/wB5GcSKfrUqsCMg5r1H
4hWVtZ2ianaxKrK4V1UDDA9yB3HrXl0Utndco3kv6Hp+favocJj6kYp7o9SnOnVWjsyQMDUqkryDTJIJY/vjI9R3/oajyex6fn+V
fS4fMKVRWejFKlKJ0Nhrt7YsPLfK+hNdpp3im3ub+2uL8nbbZZIz93zOzN9OteWqQanXjmrxGDo1lsbUsTOD1Po+318XB8wSbs88
HOa6C31ZWGCw446+lfMNrqN3aMDFIeO1dppXiaSYiKX5X7e9fMYnJkleJ6EK8Z6HvQvYyM5FJ9sjznOK8rOuNGuN2D9aoT+IpAOG
rzY5TJmtj1G71WNBguOOtcDq2tgkhGz9K4+bXJXyNxrHmvGkJOa9jDZZCk7yM5TSNKe6aZizHrVGZspnuCD+tUfPPc1VmvPlwDtX
1r1/JHJKpfc15roJ8qYLfy+tc1f6t5e5ITukPVqzbzUWlzHAdq9z61mLGxPTOa0irHnVcS/hiO3PI+WO4n1rd03Rr7UGAtbeSbPH
yIW/lTbOztCUEswDMQAOep/CvVvB+s3fgvUlS7Uy2Up/ex915xuA7EeneubF4yVGm5U1eS6HJfl16lbSPhf4rvQpj09kB7ykIP1O
a9N0v4Fa1PtN9eQ2w44QM5/oK9tklvdS8Ny3vhCWKW5nizayN9zcfX3HPB79a09Lj1oaUmnyWMjO6bZpLq5BbLDDEMgJ+mMYr8px
/FeOknyyUfz/ABOKpiZ9DhtM+C+g6fEW1C7ublQNzjd5SYHUkL2H1rZmt/hp4VsbbVfstu8F0+yCZE88O/pvOVB+pFdjpnh/XdOh
OnLrnnW6n9yZoRJcLH/cZ2OGA/vFc+tWY/A3huIX0X2UG11Afv7Vjm3Ld3Ef3VY9yMV8Nic0rVZN1qrfocbq33Zjy+KbeDRzqWg2
L6g0eN9rCyJKoxkkDkMQOSFJrMu/GXiK+0+01Xwvpc9xDKSJIiilmB4JR92FZD/C64NdXpen+EbFnfR1tBJaoSzRsrvGgHOTkkDF
ZM/iuW4t7fU/DCQ6lbNuZ7cN5dxIg53wAnnHowGe1eLKab0jf1JumTnQ/EUGqWWsWeoy3kWFE9nettC56uhjGAwzgqQVNdjqenxa
pp13psxwl3C8LEDkB1K5H5155pvi/wAS6zpM91aaJNaXErsLPzl3JtU43TfMhBJB4HT3rUEHjXUbyH7XPFp1m8DR3KQtvcuRhXhY
qChB/vE/SuSbd/eaIaZDpXwy8P6VptrawebHe20aob6F2imYqMZJBIx7civQI0EcKwsTJtUKS/Jbtz65715BpHhHxJBqyWerX0sl
paMs0N9BIVmnwf8AVz5Y/jtGDXrhcE1nWlrrK4WfU818R+Dp4Hk1Pwy7QseZLdCQD6lMfy/KvO49Z1OAskpWTPDK8Yz174wa+i5H
RBukYKPVjgfrXm/imy8PXm+5iu4orzvtO4P7Hbnn3pQrvZj5UeZi30W+ja1lh+w+ZkED95A27qGRuQD3OTXyx8T/AIJXulSSaz4V
j3wt872sZ3DHUtAf4h/sdR2zX1klsrcN3xVmKNLVGEx32p5kjPIHfcvoR7V0KoTOmpLU/LQT3MbFQ7KRwQeOlXYdV1KP7k7fnX2d
8S/g1pXibVbn+wnS01sQi5UcLHco2cBwPuyZGNw68Z9a+N9V0nUdDvpdM1W3e1uoDh45Bgj/ABHoRxXRGSkcE4OJ7H8F/Fslp4tG
n6m+bXVUNvNnodwwrH/dODWX49jufCHiO60wIGiWRiuR6nPHtXlumXrWGoW92jYMTg1798bI49VsdJ8Uw/ML60jdmH99Rhv1Boe4
k24nl1v4y8rAkhH4GtmLxppsnEyMv5GvIi+aM5pOKZKbPZDreiXX3Zgp/wBoUK9o5zDKjenNeN89jUiySr91yKn2a6Due2xFv4ef
5VqwSMOucGvCodTvoDlJmH41rQeK9Vg6Sbh78/zqHSKUz3y2lPGa37WXpjrXgdr8QbuLiaFX+nH8q6W0+Jdh/wAt7dl9wazdOXY1
VRHucMucc1PfWV3qMcDWtysITcHVnMeGIyj8feAxjHvXl1n8RfDshG6RovYiuntPGHh+5ICXqA+/FZOMl0NlOL6nocEhAUMcsBgn
1IFasEwrj7XUbGfDQ3Eb+wYGugt3zgg5H51m7m0WmbWuuq6BK/cqf6V5IZvmr0vxISnh1ueo/wAK8bN3CoPzgn0HJ/Ss46hUeptC
TPel8zBGfzrCkvJI13eUUUc7pSI1x9TWBc+KLGD5ZL6Mnutuhlb6Z6frWii2YOaR3TzlSx2/0xWdLqtshPmSIPYHJ49q82uPF0bE
i30+5vCf4p2KL/3yoz+tZM3iLxVKRFZwRWIJ4EMa7/8Avo5atFSZm6qPV5tUn8vfa2ssif33/dpx/tNXMXfiu2tiftepW1v/ALEA
M8n6fL+tcL/wi3jrxA4aWC8vCe7LI4/UYres/gb48vcf8S9oQe8rLH/6E2f0q1GmvikLnk9kYHiHxvBe6ZcaVp/nyfatqyz3BAJR
G3bVQZxlgCTntivOkb1r6JtP2c/EMj7b3UbG1PoZd7fkorrbX9mmzR1jvtdBdhkLDFnIHoWeqWIow0TB0qkuh8uWV1JayrLESpU5
BHY+or2ez1C18Y2RtLxVOoIvOf8AluoHX/eHau6k/Z4sPIaaDWZbcBtoW4txnOcZwjHg9sVny/s/+LbKZZNF1OzuJ4fmQbmibP0I
7/Wj6zTk7XJdGotbHhWq6dPo91tXcUYnaxGPwPoR3FetfCf4heK9H8R6ba6eqXrGZUiguCdvzccN1UDPJ7VHvTXY7i2voPK1eyYp
eWzAAsU4Lr/tDFdn4X1z4Y+EreLVNcimuNTwTGkC4UAdyW6N6gZxTqO62FTTTunY/RiyuGntonujEtwyAyJE+9VbHIDcZGe+Ku7e
M9q/OPWv2jLmUsnh3S1thyBJM5dvyGBXDSeN/ix4xYwWt1fTRyceXbBwmD2+XjFYKDXxaG7nHaOp98/Fi0+HvibwvdeHvFmrWdkx
Be3lkkXfDMoO1wASfYjuOK/PH4c+PtR+F/i8alZyC5tVcwXcSH5J4c4JH/oSGuu0v4GfEDXmE+pSQ2Ycgk3U4L/98ruP8q7HV/2Z
L600C5v9O1UX2pwJ5iW6R7UkxyyhiSckfd9+K0U4LS5m4zb5kjvtV/a30yFyuj6DLOOzTShc++FBri7r9rbxY7H7HolpEv8AtF2P
8xXj/wAKLzwTaeJ1sfiDp32uyuf3Ss7tH9nlzjLgYyp6HPTr6196Q+EPhJp6A/8ACMWiqMfN5Ky8fmTUyUYvYqLnLqfM9r+1p4yV
gbjRrOZfRS6n+Zr0bw9+1loN3IkXiPR57DPBkhYSqP8AgJ2n9a9mHg/4RX0YEmh6cAw724Q8/gCK4nX/ANn34Va5EzaSx0idvutb
yZTPvG+Rj6YpXg+hTU0ex+GPGfhfxjbfavDmow3gAyyKcSJ/vIfmFdQRX5p+Mvhd46+El0PEOkXTT2cLZW/sSVMf/XVAcqPfla97
+D37RUXiSaDwx42ZLfUZMJb3gwsc57K/ZXPY9D7Ucul0CnrZn1fij8Kbu9aKzNhcUmKWigD/0PvSik5o7VymwtFFHSgBtfnvqL/b
/wBoeO3l5A8Qpx/uNkfyr9CCa/O7xo//AAjX7Q7Xs/yRrq1rdZP9yTZk/qaXUHsfonS0zPNKDTTAk7ZrjH8XKZHjhtzlSR87YPHt
iuxyCpryu7thKxmj4lTP4gdqzqztsaU4p3uas3ijUsfJDGB+JNeWeK7AatI2qJGsF4OX2jCyD/a9D710cuv6Na5jur2CJ1+8pcZH
1qlL4o8LyqV+3RPnj5eetcz13OqKS2OAt2WWMwzj2YEVlzR2HheV9fuJ/KtbcDzOM/KTgg45PXj3q7czWDai0Wnz+buBZRtIIA/h
Pr7flVPxDbJq3h6/sGx/pFvIo9M4yP1AoptxYTV0ZEHxV03xVqM2jeHLaQWsUTSXd7L8qQw4wWx1LHoo9a+S/iN4tXxDq6Wtinl6
dZAW9tCp6RqcD8T3Pqa9E8VTR/D3wjF4PtWH9qakFuNSkU8gEfJDn0XqfevFdEsxd3zXkv8AqbQGWQnsB0/HPSvSiup5s5PZm54k
1i7TT7bTZGAfZtCIAFjj6YwO56Z78nvXGCeVo0gZmMcf3VJOBnrgdKl1G5e9u5LqXq54HoB0H4CqYOD7VoloZNlncccU9TmqxcYp
PMPaiwi2zACot4BqqZP7zVH5o7D86dgsXTISMAUwB3OO5oguYUIMse73re0eDVddvo7DRbB7yZiD5cSkkj3I6D3OKTC3YxJbRowC
7Lk9s5x9ai2xquFXc3dj/Svo1fBPj23i/wBD8CafGxH3nxMw/wC/kpGfwrgLn4SfEpnaR9Dl+Yk4Qpjn0Aap5inBo4vQdWbS7wNI
5SNyPnHVGB+V/wAO49K9yvrXRfinYraX0sdh4kt1AhnJAS4XsGPTJ7GvL5fhT8Q0HzaFdH6KD/I1Xi8N+NNFZY73SbtYweMxnK/7
v+FDtvcuLa0scfreg6t4dvpNO1i2e2njPRx19we4qha3U9lPHc2rGOWM7lYdiK+k4PEKahpsOi/ErS5rvTm+SG7KFLiH02OQN2P7
p/CuS1b4P3UKHW/DV9HrGh4ZzPGC0kOOdssagsG/DFCl3Hy9UZzfEGXWLNbXVI1DhQPMT5c8dSOlecajARMZYzuVz1r0rSvh7pWs
LbRaZqsrX10cLbNaShsn0bG0j3zX018O/wBn/S9DKan4rkj1G8Uho4AR5MZHQsP42/Qe9Zpxj8JXJOW582+A/hDr3ijy9Q1BXsNO
OCGYYklHogPY/wB48fWvq7RfCejeF7Bba1hFvAhBPdnb1J6sxr2xdMhysNugkkIwqAgAD1J7CtaPw9pOip/a2tOrzJ90t91D/djU
9WPTPU1Em5HVGMYep82+IdUt4bR7eztUabJXzJk3hOOiR9ZJP9kcL/Ee1fKWvpqKyvJEsipGx3MTu+Y5+84+XP8AsrwOlfpTf+Hp
PEMguNQhS0sVVhFAF/fTA84lYDKIT1ReT3PauC1L4UaPqMiJqSRrZQqMRxIVAJ/hTcMKq+vJPPSmvdM5rmPzdlv9QH/LZ8VXN/qX
/Pd/zNffVt8CPA99dSxpG07H7qxEqiL7nnn6n6Cqt5+zd4WiUSyCVCx2xxxsWy2OM9enfjFaqRz+yZ8FG/1TtcSY+tN/tDVFPM75
+tfZj/s76XctJHazuojPzzlv3EYx0yRl29l496ozfs0x3En2bR9RaSUYLNJGQqjH8RA4P+z1p8yFyM+RRq+qp0uHqQa/qqcGc/kP
8K+rYf2XruHUYV1XUkFiWJlaIHzCoGSFyMZPTJ6V7bpvgjwP4bgWHStGtU2DHmSIJZW92d8nNHOilTfU/O+DUtduiBAssx/2I938
lNdJp3h/4ganIkVnpN45kIUE25C8nHJKgAe9foItxFB8sCLGB02qF/lQ1/Jn75x9an2nkV7JHz9ZeAPFng2zQaFpf9reI5Rlr+UR
pb2ZI+7AHI3yDvIRgfwjvXCS/Av4ka5dPfaxLbRzTsWeSafe5J6k7Q1fXP21z1qM3bnjNJTZfIj5itv2a9QK/wCm63bxE9fLjd/5
7a2bL9nTR7K4S4m1uaV4yGG2FQMjp94tXvzXDnvVcys3U0c7D2cUeS2/wI8CQkvdyXl05JJLSquT/wABUfzrag+Evw5tSMaX5uP+
eksjf1FdyWzUJY59/elzMrlRDpGi+GfDzNJo+mW1q7rtZlXJKnqMnNbKajFDxFGkfb5VUfyFZLHP0/Wqjlv/AK1O5SRvy6tK/Bc5
9jWfNfM4PJOazl6c/nSkDGD1rWDHYebpz0pjysR1pAFoI7Z6V6FKdi0iAu2aaXYYFTYXvTCmRXq0qpoMEpIznNcf4lYPe2iy5dCr
DaDjPzDp2zzXXqv+RXHeKoyJLOQjgbwf/HTX0GBqrnsawlqaN5pWl2VtvhtvKlYHAlZi4x6BMgn61r6Q5Ojxf7LuoHbsf61Ra9tJ
QzpcQx2W0thXZZs7SNpXPPNP0OQHRyO6zN/6Ctdjqvl1L5tDkvHssiaJNNEQGiZXB68g14WNWupEJlhjdf72wD9RXvHjILNol4p/
555/I18/Ry29vDutp3FwCe3yEfzz9RX1GWV17PU1jJrZl+31Z0IVRsU9QTlf1rbcWzAGUqm4ZDRsGXn1xyK5WC+s5cpfQkk5w8Z2
sD7joeaWCxurtXayHnbOqr9/Hrt6n8M17LdKSO6ljZx0vc35YZoxvXDoedwOf1H9ajScZweKwIr68sZCuSpBwykfoQa14tSsLsBZ
18pz3HT8v8KyWKr0Xo7o7YYilU02Zpo4arKOUYOOCpyKpraS7fMt2EqDnjn/AOuKs28ckzrEFO5iB+Zr0qeZ05x97Q7I0ZJpo6W6
nZWKg9KzjI7dSas6iwW7l8tdyBiFKnPH481n+ao/hb8qwhirrRnZO44se9Rs4AyTTXkYjhD9TxWTd3qQfxbnxx7V0QqtnFVmoq7L
VxdKikyHAHasG4u3nPPC+lUpZ2kbc55qAvXQpqO54lXEOT0LQl2Nnr612+i2lhdwTTPGZWA/dqhA5x/FnPftXnRkq/pOuXGjXiXU
HzKD86How7g1x18T7rsc8a1nqe4eDdEtGM15eruNoFcLjOGYkL+WD+JFa+q2Ek9y7su0g4AxyMZH4/Wp/DOo2V3Eut6SPtFvOPKu
bYYDbOpUejqclfXt6V3N7pkTxx30Enm284BjmHRwOx7Bx0INfF4rMZe2bbHOV3czfA3ia+8H3Gx8z2ExzLBnp/tp6EfrX1lpt7Z6
nZxX1hKJbeYZR1/l7EdxXx3cQGNyCu0eh612PgvxdP4VvMPul0+dv30PdT/fUdiO/r+VfGZzhliL1qfxfmYVI3R9Ca94bg1xI545
5LLULYE293CcPGT1GOjKe6ng1mWHhLVGdW1zWZrqJoXhmgjLIk29dpZ9zMR7BNuDWRffFjwxbZFss90f9hNo/NiP5Vx198Zb1iRp
unxxjsZWLH8hivjo0MU1y8pzOJ6xp/gPwrpssVzBZ754UWNJZHZmCJ91c56Cukjs7CzJlhgigzyWVVX9cCvlu4+JfjC+JVbxYA38
MKBf1xmsS61bUr05vrqab3dy39cUSwVV/HIxeh9VX3ifw7p+fteoQKR2DBj+S5Ncff8AxP0C3DCzSa6I7gbFP4tz+lfPIjAlUIN5
HUHnJ/DtXb6fArWTpcxpGsmM5ABx6ZrCWFhH4mCk+h1J+Jeu6iXGkadHGsYyzSMX2j36D+dZM/i7xUxQ3txsjlJUGEBRkdR0zVKa
S0+WITGQgBQEyT+S1ANLupx5phcIP4pBtH5uRWbjRtoiveubivcXgDzyvL7sSf51OtoOuOtc5J4i0bSF8m91OzjYfwiTzX/75jz/
ADqp/wAJvbzHbpVhqWpHsYbfyo/++5Olcdmnoa3VjshbhBudgFHc8D86yNb1TS9HsvtmsyeVaAgqn/LW4YchEXrgnqa4y/13xbIu
4Jp/h+L/AJ7Xs4mmA9QM7Qa5m38U/DDw/fHWPEuvnxBqq9HAMoQ/7IA2irSZDaPTPCdpqF5f3PjHxEv2a51MrDbW56xxDOxAO7Hr
jrWZ8RPh94c8f6f5N9iC+jDrBcrxLGV+8CpwWQdwfwIrhdY/aL8KztAmm6PdXslvKs0W7EYDrnHQk9DjgV5drXxm12O/kvdI0aDR
ru5QrJI4eSRlY5/5aHAH0FaRUjKVSFrM8H8XeEda8Gas2l6xGFYgtFKhykqZwGQ+n6g17e+bv4QWFhrKNFcrOwtSy8PGyhshvQNk
fWvHdf1TVfEWpx6nrdy93OxOWfsBztA6Aewr6J8PTReO/AU2jMwN7o+XhB6mJjkgAf3TmuvpdnGmm2kfKLWccchjcMCpwfwoFvCD
wD+dd/qGnwXA2v8AJLEfnwMHj7w+uORXMlNNEbEu27a2B/tfw/h61ojF3MRokHQVEUA7VuM2mAcbiSB+BI579m5rMnMbHMQIHGQf
XvQBRYU3pVopkdMVEyc+tAyGinlabg0AJShiMYOPpRijFJgXYNRvrcgw3Drj0NdBZ+NvEtljyL5xj15rkqWpcU+gXZ6v/wALh8Vy
2DadfeTdwsMfvE5H4jFc9cePfEEo2QSx2y+kSAH8zk1xNFJU49inJvdmnPq9/cy+dczvM/q53fzpo1K7AwshX6cVnEZHFR89quy6
EmsdQuWGGkYj61btNQu7eRZoLh4HHRgSP1rABYd6srJIkavkNyQAee1JpAegW/jvxra4EGrzlenLFh+orZt/i342tyPOuVm9nUH/
AArzKDUFjILRcj+6SK7zQfGNhYSA3ccrJ6Yjcfk6muadGL+yaRm11OztPjTqXmpNe6fDM6DAZWKsB39a7jTvitZXC/a72wuLON1w
ZBJ8h/3VPU9uBVOy8beB7/TLm4bS7aY26Zdp7ONcZ4ADIwG4noMH8q8G1vW59au9zFYokG2KMcKiDoBWH1WnLoautOPU9t1b44zx
Yt/D1oqKgwHl+Zs/3sLjmvP5vF3xH8VyfZre5urgk/6uBST/AOODP510/gjSNH8qO4ttHg1ic45ublMA/wDXIMvH1zXt0d741srQ
+RpraTZYAIso4I1XP/TTcCKOWMNIRLXNPVyPn/TPhF8Wmm/t200yeOeL95ulZUdsc4Ck5JPv1q8INI8RQxaneW0g+zSqNTtI/llT
Bw7pkcHg5GPavpbS/Eus2FmIX0i8vWxu826njY/o1eMeO3a11geNNLs4dPnA/wBOt/NjxOp4JCBiS3Y4HPXrThUk3aQSpxirpn0H
4W8A/BuzsrfUtHsY9QWZA6SyK9wxz6jBAI6EY4NejfatMtYxFY6dMIxwAirEo/Mj+VfI2jeKH0ayXU9FnmOg3rZmgicg20xHXA7H
v+fWuf1X4lW00rr9ovXGSNqqv83Zj+lcsqE77nRGrBI+0mvdJPN0YYT6PKjH9KzJvEXhO0+9exIRz8jEfqMV8Kz+N2lOYrSab3nn
bH5R7BWdJ4m1aTmCK3tf92MM35vuP61aw8l1E68TvPjZoXhye+bxb4QlEolOdQgT5trH/lsMZwD0b357mup+Efxis4LFPDfjC48s
QhVtLpgSCvQRuRkjHYntweleAapq+sXdvJBdXk0kbx7Sm7avryo4rioZGh4kB2Z6+hrrVPmjys5HUtPmifo1f/FLwFpxZZNVSZxx
tgVpCSPoMfrXG33x30JMrpmm3V36F9sa/rk18n6VexXW4nHmIM4x19TWvHJwSeprF0kjb28nsev3Xxj8Sz3ccun2MNtArbjBK3mI
+c8OMDI55GcV5dqfgvWdR0jVvH+nQRJaWdyn2q3tlKiDzQSJEGThARz6Z9KIWUD5jyP1r7E/Z0sLTUfCHiC0vohNbXk6wyxtyGRo
sFT+Bpp8uyJd5asd+z38WJfGGmt4W1+Xfq2nRgxSsebiAcZPq6d/Uc+tfTHUV+X+s6TqvwV+KZhs2bGmzrc2bH/lrauchSe+Vyje
+a/TDSNUtNb0m01mwbfbXsKTxn/ZcZx9R0NKas7oqnK6szRBozSUYqDU/9H70zRmkorkNgpcVh6p4n8O6Ihk1bUYLYDs7gH8uteO
eIP2kvh5o4aOzlk1CQcYjGF/M0wPoDbmvhb9qzw3JaeINK8VwDbHeQ/ZpGHaWI7lz/wE/pV2+/aU8a+IJDa+CtDbLcKRG0jfyxWJ
qHgv4+/Eu2YeJ7fbZBWkWKdljIcAlSqjnPb8aVwsfUfgH4h6JrngPStf1C+hgkaBY7jzGAImiG18jryRkexrG134+fDrRQ0SX/2y
fokcIzubsM+5r4I8EaPpereKIPB/i2+m0q1kmaNnTjbN0CtngAkAE9jX23Z/s3fDHRLSW5NnLfTxxsyyTysfmAJBwMDrzSa6ji+g
3T/jHJ4iUjTnjtpOhicfOp9Dmtix8QP5chviNyK0m7oCACTXzRqPh+CdhcpmC5UZEqHBz7+tWtK8VatosiWniJPtlgxCPIM52Hht
3ccZrlfvdTsXu6NGD4s+FniDWvFeq6jb6lHDa3dy80QJbhJPmAOB6Gn6X8Hbi1w134ikiI5IiU/1NW/iI/xobxdf3XgyK4l0KQxm
zaARvGU8teVzz1zXimu+Pvi3pVydM16+uLKYKGMbqqttPTp61oozkrJmEnCLu0z6PMWkeFmg8zWUlKbsvcOu8nI9D2HT60x/EtrY
6Xe+JZ5Y57C2YmILgiSfnYmckEcbm+nvXxxZWer+LdattOgdru7vJAgJ65Y8njsOpr1z4hPFNdaT8L/CxD22m4t8r0knb/WyNjtn
P4CtI0bO7ZDrtqyR57qNprni6y1bxpJIkkdvOEkDMA7M/JKr3A4H1NTW+mESad4IglSK71CVGu5XICqW+6hP+wOT6muu1nQV8A6U
h1CcSM0hkt7b++FGI3kXtuYltp5wBnrXnnhfTNb1PWINYhCNL9oDo8/3HlVg3IPUE/hXTe6ujm0uVfFWkjStaurKPJiibEbYwGXs
fx61yjbV6817t43l1HWriQ+I721SYyNK8NvgKJDwScck4wPwrye4sdPjOFlB/GnB6akzsnoc6ZT/AAgCmF3bgmtbyrLOM9amWztG
GVZfzq7k3MGjFb6aaLidLa0UzTSsFRI/mZiegAGSTX0t8P8A4EQW5j1fxonmPw0diDwO+ZiOp/2Rx6ntScki4ps8i+H3wn1vxs6X
subHSQ2HuHHL46iJT94+/QV90+DvBGh+FNMjs9Dt1hjfG9gQ0shHeRuTn26fSr8NvHDGscaKiINqqoCqoHQADgAVaDMF2BiF64B4
rFzuzqjBI3MWNuVWbnB+YZJJHsAev1rOaZGkYxqUQk7VJzgdhmqiipuBUXLsT5zXNa/o66hbnbw1dEvBx3p55GDQB4YrtYh9M1q3
W7sZeHSUblI/Hp9RXOXHg7VNEuT4j+FmoNFJjL2LMCSO6ru+V1/2W59zXvt/pVreKVkQGuCv/BM+8vps7wN1GDS1QmkzhfDvxT0V
5v7P8Rwf2HfqxWQFD9kdu5K/fhY99vHtXuVmdGuIonMnlrMPkkBV4pB/sSr8p+jbT7V4D4z+HnijUdNmvb/7NdfZkLCaT5JABzje
Ov0Oa+ctD8aeJ/Ck7HSrt7YZw6A7o2+qHIP5VpbmMudxep9veNvE/hnwZbO1zL510wPlxIfmPpnFXfgf8W4/Fthe6Rrkfn3WmS+b
bk4ZhA/QZPUo3GfQivkqTxp4N8XjHi7Smsrtxg32nttP1aJiUP4YrpPAOjyeF/Fll4h8JavbaxZBtlxBu8m5ML8ODE/DEDn5SeRT
5dA57y8j9Cz4h0dvvxOM/wCz/wDXqG5u/DOoRiK7TegOQrA4z+Brm7C4tNTDNZMHKnBVsK34qef0rUFgwODCc/SsuZnVyo34bvQ4
0EcEqxqOijIH8quxvYSf6u6B/GvKfHHiLT/A+htrN9EZcOqLEDhm3HBI9h3ry7Tv2ivCKsFu9OuoQerKVbHrxxmrTbM5cq3Z9KX+
mNfTwot4kdpGdzKmPMZvTPQD8M1s29raW0SwWyKka9AP8818ma/+0V4eEfl+HdNluZCPv3HyKPwXJOPrXPeCPi9qXiDxN9i12W0s
rBo3dnOUKlR8oUg8kn17U7ta2JvG9rn1h4n2JFCR33/yH+NeV3TMzHmtJNX03UG8vT75bvZE7ELJv2jKgcdqyJ25qb3LasViAQe5
qJCcsD1/lT9247R9aCqgkj6UCHE96gc8nvUp+7701La4nz9niaTHB2gmk2luBAGP1pC351eXR9XfAW1fn1AH8zU6eGNdl6QBP95h
/SodSC6lcrMcEHg1C/BrqY/BeuP94xJ9WJ/pWnD4Av3/ANddRj6KT/PFL28O4+Rnnxyev41AwzXrMfw6hP8ArbyQ/wC6oH881ow/
D3Rk/wBa80n1bH8hR9YgHIzxPpyaYXx14r35PA3h1OtrvP8AtOx/rVyLwtocJzHYwgjuVz/Oj60lsi1E+cvMBIwfwqzFDcTECKGR
z/sqT/SvpOPTLSLiOBF+igf0q6kAHAGKtY5raJXKfNM+l6jawfabi2kiizt3uuBnsOaz92K91+IUGPDRf+5PGfzyP614JmvUw2Jc
43ZDYbj079KgubW0vgq3SbwhyvOME09s/eHbmmE4yc5r2KVZrVMaZAumaZFzHbID7jP86sPhYRGgCIvOFAH+elHXikmGEwDjNenC
u3uy0cb4jXzNLu065ibp9K+VVuGzz1HFfWOsrutZ09Y2H6V8fSsUnkX0Yj9a9nD4zkRE5tGujg81bhungkWSJijL0KnBFYUZlc4R
Wb6CryWl+3Ihf8q92lmCtsONU7GPW4NQDR65ELssciYHbMv0bv8ARs1QvdMjQG406X7RBjJ4w6/7y/1BI+lYDW17Fy6EVJDezQsC
CQw/pXdDFQfQ2VVNamlZ6pcWbhonIxXbaf4w2ctFH5pGA5Xke/pXLD7NfojXUeGkBxNFgZPAwy9CePYms650+e1JKESoOpXPH1B5
FXLklrJHoUMbWo/C7o9CS/ifncKWS+gVcswH415es7DocU8zk9STXRGUF1Or+1W1qjrL3WVOUt+T61z7TFzuY5Jql5tRtLXQsVGC
0POrYmU3dsuGQVC0uKptLUTS1w1sejjlULbS1Xkk5wKrGSo2evFrY+5hKodd4U8W3/hTU1vbb95A2BPCThZFzn8COoPUGvuTwP4u
0S/sDqNhOv2K/YGZZIll2zDgh0JG0kHkj73Ud6/OrfzXWeE/GGo+EtR+1Wn7y3kws8DfdkT09j6Ecg187jOWsnqKFe2j2P0pbSfC
urRnyIo9x5/0SULz/wBcpuB9Aa5bUfBGk2+St1Naj/p4gkAH/Ao9615hpGoQeIdOj1bw9K1xbOOUH+sicdUkA/Q9CK6+2XxfZ7xB
ctEYSoZGlwwZ/ugjPVugr59wnD4ah1JdUxr+E7Vv9TrFi/fmYIfycLVQ+D5Cci+smx6XMX/xddlZarqw02a51gPNPGzJ9nbykYYA
wcyjBHJzz2rldR8eeGdL2trraZaFkyISkdxLkHqdi45HbsR71ySrVV1Ik31ZRbw6tuR5+pWMYHc3Mft/tVVKeHLQf6Vr1kP9mN2k
P4BFaud1H42+A7df+JfpX2uTH8NtDEufqQTXB6h8eNYYldE0m0sl7M43t+gUVyTq1GYucep7FDqmhI2NNh1PVGOcfZrYopz/ALcm
2rr3+rxp5keh2tgn/PXVboMR77U/lmvlDVPij4/1Xctxq8kUbfwwARj/AMdGf1rhbm7urxvMvbiW4YnkyOW/ma4pRb3Zk66Wx9g6
h4/tbMGPU/GNtagdYdKtwT9N5BNcFqHxJ8A7i8lrqevy/wB68nKof+Agj+VfN5+VhtGBn0p5c8ZrP2a7mTrvse4H4wajGwg8MaJY
aaXIVNsfmSZJwOT1Na+ow/F7VEP9uaz/AGchXJjMgQgY/uxAnsa8F0u+FlqdneOcLBPFIT7K4Jr6d8TePfBE9wZW1NZY3ReIVZmy
N/tjow71lNNNcqLhLmT5meaSfD6yaVm1rV7i8k4z5a9STj70hJ7elbEPg7wtZsqQ6cbljn553Z/4d33V2rVe8+KHhaF2bT7Ce5b1
lZYx1z0+Y/yrm734waq6lbC3tbUHPIUyN82QRluMYPpUqNRg5QW57R4ctDaXll9msoraFpCj7IlX+8ADxk9Vrzr47GNde0wZBkFo
QwGMj94cZ/8Ar15VqHj/AMSaiCLjU5thydqN5a/kmBXG3WoXDvv8wuT1LZJ/M5rSFKSldsznUTXKkaNzIFRTz1I/Suz+Gfi8+GvF
NpPMcW0reVMOxR+D/jXl4u2Zh5+WH8qC22QSRnjrXVboYrTU90+JulJoviS5jg/497n95GR0w3INeRSrhiO55r1zxHrdr4n8JaLc
O4/tCGMwMvdvLwB+leTvtk2levQ0kwl3KRTFAQVfEJ6nnNSrbk1ZnzGX5RNI1ucelby2mOO9SmzzwBmlcVzlWixUJSujntNuc1mS
Q4pXKTuZhU0mOaslTTCuaBlfFHFTEc00rTuBHQKftp6pmkAiLnmmSx7G9jV+KMk4qxNbiSEqPvLyKLgYlPGKQ0nSmBtaXpY1Fpcy
eWIlBzjOdxA9avP4ekVVZLmP5gWG4MvABPofSsqw1WbTjJ5IVhIAGDexyK3P+EhN/wDPLbqhhUYIJx8o4GKzd7jSC8maC0g0Czyz
A75dp+/Mw6f8BHA/GsO403Vocme1lTbwTtPH5VZsLuzhujPqBfc2GUqM4O7Jz+Ga9HsvEOgI8k6Xu3LSylHVlJLoQFGMg8mhtroU
keXWFxYR8XsEshzw0Umwj8wRXRza+0Nt9n0i/v1WU4kincMm3tgqRk59RXEjip42+cfWqaQm2jstMv8AUrmR/Pu5SCuCN59frWio
UtlgWPqTWboMW8SN7CuoisjL8saljjPH0Pb8K5pOzLSbQ7w/rsnhe+Z2XzdMu8R3UJ5G09T7dciuh8R+G47Ror/Tm87Tr0braUc8
f3CfUf8A1q52K1Z43MkX7s+vQjvXT+EdbttNdvCevMX0bUTiJ2/5YSHoQe3v7U07opK2jONMDK2DVhbYhP8AOa6TXtKn0bU5LK65
dPmDj7rp2Yf1/OsdmXBFQ7jSOdvgACAOKp6XbQ3dw9tMu6ORSCPcenvWlcHbIOMg5HIzj3HvTdPZZr43ODEh4APYD+taJ6GbWpz1
xbXWi3gj3Hg5jcdx6f412GnXi3kHmLw6D5l9P/rV6BY/DDxh4ytA+m6PcXFvJzHNgKv1DMRXA+KvBPi74ZalDaeI7Y20kyb4pFIa
N17jcOCR3HalzKS8yrOLv0Ny9jih8kwhxuQF1fG4MMjt2PUexr7X/ZpRV8F30n9++YflGn+NeO/Bj4ZeCPiLpJ1e81aaW5hf/SrC
MCMxk8D5iSSrY4Ix6V9keG/C2h+EdNGk6Bb/AGa23mQruLEsQASSSTnAFc0nbQ6YLqfNf7WHhxJ9G0fxhAoEtjMbSZh1Mcw3Jn6M
pH411v7NPiM6t4AfSZW3SaRctEM/88pf3ifkSw/Cup+OunLqXwn8RxMMmC2Fwv8AvQur5/Q186/sj6i/9ra/p+fkktoZce6OV/8A
Zqq943JtaZ9z5xSZqNi3alyazNz/0un8VftWwKzWvg/TGlcnAln/AKKP8a4eHXP2ifiVlbGK4tbaQ/e2/Z4wPqcZr6/8L/CjwJ4Q
Rf7I0uLzV/5bTDzJD/wJv6V6FtCjCjAFcVjoPijRf2XvEOpyLdeNtf5blo4Muf8AvpsD9K9p0P4E/CjwxteeyW8nX+O7cv8A+O5x
+le2scKSOoBr5q8XeKNc07RJ7mycC6EqKspXeQGbnjvWcp8rNIU+a7PfLKXw3pcQh05ILdBwFhQKP0FXP7asB0dj9Fr4mPxE+Ia5
FyYolX/lo22NSPXkZrPPxRvXu4NPGqSX15O4UQ2xJJB7A8c+54FXzSFyR7l/9ov4aiW6k8f+FomKtzfwqvIb/nsAOx/i9+am+Dv7
RcEenjwh48lJVIzFbXvUgBcBJe59A351S8T/ABH0/wANW7Jds93dsuDE0hdB6hux9+MV833XjfU7qWQ+H9Mgs1kYsTBCN2T/ALWD
VQcmmmZ1FGLTTPZ7/wAf20k32LTNNubqYcDCEc9PTpUJfxReDfdmz0qJv+ezhnA/3VzXz/dav4yuCRPdTDd237f0zWTJYeI7jljI
565LE0KikDrt7n1p4K1/RfC+t+Xq2stf2N5G1vPHt2RRK5/1iZOQV9u1eF+N9A8Gx63dSWviU3tqGPlyvl3KnkDHXjp1Ga8rn0zV
I32THBPGC1d/4M+GFxr+pI+p3kEWn2o8+9KPuZIl5OcDAJxgc1oqai73Ic3JWsegeFrXRPh74UuPHtu0kl9qKPbaaZgAwHR5QvOB
jgGvHND1cDV5tSmnlhdVZvNjOGXPU5Pr0/Guq8Yave/EHxVFo2gxbLO3UW9rFnakUEf8THoAAMsxrjdTt9PjuhoejSG4tbdwZ7oD
BlbOGZR2UdFB+taJGb8iXVtQvPEk1xfsWMNuuQGJPGfU9SepNc2l5dR7NkrDyiNoBOBjmvU73RYNKvNc8PQHKQoRAT1ZSAyn6kYr
xvzCpxVR7ENM9S1/R7u4jttegTNrqUXnK4PG7O11PurAg+3NcbLZSgsDEx29cc1618NPEb/2PdaAzrmNvtFuHwQS2Fcc+4H4E1yG
vWc1hrUkDEBLg+YpPQbjyPqDxWd2nYpx0ucKFBPArsvB/gPX/Gt99k0iD92mPNnfiKMf7TevoBya9L8CfBG/1h11bxK7Wmmk7kjX
iaYdsZ+6p9Tyewr7o8G+AIbewgt1t10/TYgPLgjG1n9z3Ge5PJpzqJFRpN7nlnw5+EWm+FrYz6RatqGoABZrxlGcntGD90fTn1Ne
iS6NqkX3rOYf8BJ/lXqGo+I9F8NwvbJG7i1Tc8duoPlr23ZIG49hncfStWTWdOggtJ7uYWv23YIkl+WRmk6Lt65559K5HUbOlaHh
jW93H/rIJV+qH/CotxH3gR7EV9DhkkLKrBih2sAQcHHQ+hqFvs7SGA7GkA3FTgsAeASOuKn2j7Fo+fxIvqKkEoPeveGsrN/vwRt9
VH+FVH0TSJPv2cR/4CKn2yHY8WEmanDDGK9D1nT/AAppFqbzULdY1zhVTO92PRVAOST/APrrzdXe8nL29sLWI/cjDFyB6sx6n6cC
tYz5iWiwqlzgcmoNa1rRPCentqWuzrEgGVT+Nz6Ae9cF44+Kmh+BYGtYSt7qmOI1IKRn1c/0r4l8WeOda8W6hJfanMZGYnA/hQei
jsK2irmU5pHo3xO+MGpeLXfTrPNppykhYV4LD1cj+VeCPukbcakyW604KM5J6VslY5HJvcYsPccZpwMsZBRip9RxTjMqVA9xnoKq
xOp2ml+O/GOiKj2l/KEOQok+deMcYbNew+HP2k/FmkhYtQjW5QdShwcfRgw/ICvB/DGsy6TrNpqC2cV/9nkLrBOu9GcqQMr3wTn6
ius8X+K/FPiJS2o6VDbx9QIrVYwPoQKhrU1jN23PcPF/xr8MfErQ49H1SVtJnSQOJmhyDj+Fth5Hfp1rzVfCF1f4Oh6xo94hx1uP
Kf3+WRQa8I+0TRnDKGx2IrQtmW6OFsZHb1hyf6f1p8tthuV9z2DWPh/4r0/Sp7uKW3uJB/yytd8rt7AqNv615vp8/ijQ7z7RJpsx
PQrLC+OfwqqyzWuSktxaH0dsfybNVxrWrwtmHVJgevErUxXXQ+y/hE2p3c9/fX9gLCKW1HlAn52+dckr2HpXqdyACa+d/wBnrUdY
v59em1O4muAsMKoZWZgMuScZ/pX0DPIWz9K55bnVF3RFnBwB7U7cD81ViTjNMMmOtBRbDdhXoXgqDz7a7IHAkX/0GvMBI3417B8O
MNYXzf8ATdR/47WNdXg0VB6mzfXGmaRAJ9TnS3RjgburH0UDkn6CqkPiLw9Ja3F2l2qx2ihpQ6srKDwDtIB5PArN8eRzJqfhy5tV
jNwl4yx+bnZlgMbsc49cVW8ReG5o9C1vV9SmF1qNzbhWKLtjSNGVtqDk9uSeTXAqMToua2neKtK1G+i09I7iCW4UvD58RQSKBklS
fapbvxd4fsblrWe5+aN/LkZUZkjY9ncDANctoVtq2mT2Ou6jbtq8d1BHHFNFnzLZGUfL5Z4x6kVFZ6L4gtNC1LwudNMk15NKRdF1
8orIR85/iyMZAxVOkug7nW6zr2p6ak01jpb3kEEfmGXzVVWAGTtHLHFYV3401S18Lx+IXhtf9MkjS3VWchQ+dxckDlcdBWy1n4g0
3TYtGsLaK8SO1WETSS7Tv24JZdp49MGsl/A0knhOx8P/AGoJPZyCfzNu5C+SSCOMr81JWW49C7peuiSea5vNet7uK0iaaWG2hwgV
Ryd5yeO2DzV3Qp/EOuNFrc0y2eny/NFaBAzvHzgyOehPXAp9joeo4mTWr1Lm3mjaJraKFYosN1JxlifTmq8PgmxihW0a9vpLOM/L
bmciMD04wce2armRNjn/ABdp+oWuoaV5mrXbwajfCGSMOI1WNudq7APpk816Bpfh/S9EMh0+JlaXAdndnY46csTRqOi2OrCzF1uH
2GZZothx8ydAfUVtE5puV1YRxHxCP/FK3BP8MkJ/8fA/rXznv59a+iPiM2zwhev/AHWhP/kZK+dD144r0sHL3TOW4/cCBjNBGaYC
fpTwcHivVhOwkGCO/fihwdp7+1OBBxzT3xt5613wqlpnL6gpZHGOoNfM0VvpqzS+f8kgkcE4z0Jr6kuRnOfSvC7bQLO/kudz7ZBP
IOe/zV6FKv3MqrvaxzouLKFcRzsOOygVm3OoyZxHK+Peu7fwQDzG+apS+B5RnmvRhi0jH3zzqS8dvvsT9aqtcKa7q48GzqOOtYs/
hW7ToK6/rj6FXkYEF9LbSCSJse3UH6jpWwuswSESMDHIAcj7yH0x3WqEug38fIQn8Kz3srmI/MhFNY+oilVktDVmmik+bIJPccfq
Kpls/d5rP/eJ2oEj9hVrMG9w9qXDJg+lNMlQ73YdKZ8x4HP0pvGt7C9oSl6jLE1PFZzy9FOK1YNJkbqPzrllXlIhyb2MA7sdKiLH
vXajRHZMgVQn0ObH3M1y1G11Id+pzAOe/FWDDN5IuCjeUWKB8HaWAyRnpnBzir7aHdj7qn8aixexxHTpSyxh/M8s5wGxjdjpyOM1
x+1Znc0fD/ijW/DF2brR7loGdTG6jBV0bqrqeGB969Yv/jF4x1G0VY547ZSVZSiAlCo2jaWzjA9K8gj0W7n2uoHJxgdceuP609CY
4fKYcxsyn8DXLiJJ6lqpJbM1L7WNT1B2kv72e5ZjkmSRm6+2cVmFxnOOT3qq8u37xHFReeG4XLfQZrzJSIcr7mh5ucelN3joaoj7
Q3RMf7xxTxFN1ZwoPoM/zrnkyGyYuT9aQsqjLED61Cwt4/8AWyk/jj+VJ9sskz5Sbz7DP86xaJ1BpUbATLfQE0redtL+VtUdSxwK
Rr90AYxsiZxn/wCtTJ5pLiA7BgHBGeOhqbAQb94Y+ao2DJCjP86rtNAONpc5xlm/HoKYqLGzNLIvKkYHJ5FVsxA8sx78ACnYZNJK
00DIqBcbWAAwfSoEt5WHJAoEoUMsa4B/E0xpZD7Cgos/ZlXl5MUwrb/3iaqZJPJzTwGxmgTJCkJ5BNJ5ZI2g5GaBV2zu/sjvIEVy
ylRuGQM96Cbnr/wH8TWfhD4gWF9rkCzWEqvbuZVDCPzB94bunSr/AMYtH8MweKzq3gyWOSwvWJaOPAMbg8hl7ZB4rxCe9nnbdI/T
pjgCui8MtZX2rR2V65ja5DRxOCABMfubvYng/WspJ810aKXutNFwQDjFSrCF6DrV+SB4HaJxtZeCO+R1qML1xWhz2IQnNS7MDd0z
XVaL4K8VeIbc3mi6dLeQK5jLpt2hgASDkjHBFdEvwj+Ikn/MJYZx950H/s1ZSqwTs2bKnJ7I8peIMCT1NZs1qNu7ua9wX4KfEST/
AJcI1z/emT/Gpj8CPiDJ1gtk+s4/oKj29NfaK9jPsfOstvtqm0RFfTA/Z58cSffkso/rMT/JaP8AhnHxcfv3tiv/AANz/wCyUvrV
L+Yaoz7HzH5dN2V9Pj9mzxAf9bqtov0WRv6CpV/Zs1L+PW4Pwhb/ABqHjKK+0UqFTsfLgjyfrVhIvSvqAfs5TR/f1tf+AwH/AOKq
xH+z1Ep+fWm/CAf/ABVS8dR7lfV6nY+YliCj3q2iYGSOa9m8dfCJ/CWijW7K8a+iikCzqyBSitwGGCeN3B9MivHY1Zjmt6dWM1zR
ZhOEou0jntQtzDMXUfK/P41niusvIBcxlB1HT61yZDKxVuCOK6ExIMVfgGIdg6ueao5q9Gdqs/ZRQwKcx3SsR0HA+gqKpeacCKB3
IBn1qVGAIycU4YowD2oC5u2usGziZYJMFh/dH9a67QdRkubKeWWQu3mYBbsMA15rgVIGYDYrEKewPFZSgmNSseixavDHA4u5kjfe
3Gf4RgDj6CsnUNe02aIwjdLkcEDGD6g1x4iT0qRY0HahQS1G5n0H4V1KHx74fi0C8kVNY05c2crdZF/55n146V7x8JvhH8PvGmjG
81W5u31G1kMV3ZlxGI3ycYwMlWHQ18NaZfTaVeRXtoxSSJgykHHIr6XHiO6vdJm8a+Gpjb3F1A1rqcUfy/eH+swPcZz1FZ1Ivoaw
kup9jxfAv4VwwtbnQkfcMFpJJGf8CW4NeX+J/wBlrw1e7pvC+oT6ZL2SX97H+vzCvmLSvjL8a/BUML3FxcT2bqDGb2MyxuvYq56g
j0NetaF+1/d4VPEehI+OslrIV/Ha2f51k4yWxpzQe5jXPw9+Ovw3c3GhzSXttHzuspCeB6xn/A1VvvixfeL9Hm8HfE/SvtkR+7KE
8m6gkHAkXjBIPUdxwa9+0n9qD4Z3+Bdm7sWPXzItwH4qTW3qHjH4F+O4fL1LULKR2HDuPKkX6MRmkm+qHaPRn55aBrviT4X+KY9V
0aco8ZOxiP3c8WeVdehBHUdjX6efDX4jaF8SdCXU9MYRXUIC3Vqx+eF/6qf4W/rXzZ40+GPge8s2TTdetrm0blD5qGaJuxH94evT
NfLun634n+Evi1LzS7kCaBvkkQkw3EWeQR/Ep6EdqrSfqTZ0/Q/Sv40XkVh8LPE80pGGsXiGf70hCAfma+V/2Rrdn8Q69dgfJFZx
pn3eTI/9BrN+Mfx50z4gfD3TNF0hGt7u+mEmownpH5OCqq38SsxyPYc17N+y34Vk0XwJNrtwu2XW596Z6+TDlFP4tuNJq0Ck+adz
6cHSlpoI7U7IrC5uf//T+8utcxrvjHw14diaTVr+KEr/AA7gW/IV8F+Lf2lfFPiRnsdAjNvC3ACDk5+lcBp/hTxZ4wuFuvEGorp9
s5y01y/b2Qc1ytdza/Y+pPF37Ueh6cJYNAtvtLjgO/T8h/jXyrrPxg8Z+IC6WKGOLOSI1JA+p6V7n4X8Hfs/eG2WbXNRk1y6XBPm
YWLPsgPP4mtPxfL4e17Q9X0fwXbQxQ3cZWDygijsQOOnSolZWdrmkeZ6XsfG8w13VZc6tqCwK3UySE4H+6CTXsfg/wAO6Z4U0qbx
Fb3X2yaaHImK7Nqtn5VByfm6k9xjtXmVz8L/AByjBDpzsGOMqynqceter+JS1r4E2wAgSyGJAPRD5YA/IVs9tDGN73Z5PDrHhu5v
ptY8TSvcvvPlWqDIwP4nP8hWrP8AFOziiNvpGmRxxgYG7A/QVxFh4c0eZv8AiZal9ncnlShH6mu0tfB+iRoJbK5t7k9i8gz+Rp2R
F30ORfxLqt1ITY20UJY/8sYhnn3rYtvC/j3WoRcorGNxkb5kU4/3d2f0ruU8Ma7EuyC3QKBnCOg4/MVoWHhHWbl/PvDFaWcZLTXE
jqVRR14UnLegpN22Eo3ep5gvw38WXNylssSvI5wSH3bR3Jx2HevQfHM1p8NvC0fw/wBIfff3W2bU5v4ixHyx57BepH+FepaXr2i+
HfDVz4os4WisrV2isDKfmvp1H+tcddkZ6DOPavkfWry91y+n1S6YyyTOWZj1JJyacW5blSSjsTaffzR2Mmkae4ha9wby47lRyIwf
7ueSB1PXpTZdFEEbNbCWRR1ZCGz9QOax4pUjXY421q2d5LbuHt5Sp+taGR1F7qk9zbWGvxg74o1srnIwd0QwhI/2kx+VeeXdhI00
skCkxj5+BnCk1358WEwtZ6lapLBcDbKyjDgDoQRxuU8jP0713/gLwLrGr6il7pbKmmFRuu3HyEHqqqeWPt0Hep5rFpX2PF/Cun6x
qWrQ6fo1vJcXMhwqRjnB6knoAB1J4FfavgH4SRabNBcaqo1XV87448booD7Z+8w7sePQV6j8P/hnp2l2zQaBbi2t5GzcXjj55Tnn
nv7AfKK7bUb4abpFwfC5jt9Ptji71KZtpcg4KwHa25s8bsbQThcnpz1KvY3hC250+heFIbErd6jie5HIH8CH29T7102oxX11biDT
7gWrOwDy7dzKnfZ23ehOQK8bfxDe6Nbw6hYPJLNO0UQtZ53umJkYbskEIrYyQOW9QOa7CXxbqi3pCWtulnEjvcSSTHMOB8gkZQU3
MeNi5NcblK+pu0GleC7nRrq9ks5In+13JmjmnDSywJtAON33nZsnJOB71Vk8IavHqs2qQTC6mtlxZSXjBsTSDDzOFUfcHCJ9elUZ
fH2r2EUc+rw2NoZWJSAyOZmjH8RBwEyORvIro9N8aQS6ct9qsS2ktyS9vbI2+Uxfwu/QLu6jOBjFUmyWupm6JoHi7Sryexju41sm
RS1wwBd5nJaWQLyS3QAucD06V3OnaVZ6XG4tlLSSndLK53SSN6sx5P8AIdqw5PFsEIRJ7fFzc4a2t1ljaSVT/EcHao9y3NaVjqOo
XUri902SxjRd3mSyRkH2wpP5mhsNzZwa5zXvENnoqeX/AK66b7sQP6sew/Wuc1rxozMbLQvmPRrjsP8Ac9fr09K841zXtC8JWbap
4juP3j/Msed0sjH0HX8aqNO+rBto1b6We+lfWNbmWNI1OWY7UjXrgZ6fzNfM/wARvjfHEkujeEWKR8q91/G3qE9B71558SPi3qni
6VrSP/R7FD8kCHjA6F/U14hLI0jbmOSa7Y0znnV6Imu7ye9laWdixY5JJySfUn1qlwDSk4zUJLGtrHOSNIF6VCZWNBXuTUTcDNVY
Bc561LiNBlz83Zf8ak03T9R1a5FppkLSynqegUepJ4AHvXYCx8KeFxu1R/7Z1JTzBGSLdD/tN1f8OKRVjS+GepnTddS8/sc6oF4y
OBGO5yflH419TeIfjB8P9O00WhsluLgJ80J2sFY9R8vB9+a+Mr/xVretMtlCVtrdjtS3gAjjAPbAx+tereGPgyl/YS6l4i1eK2Cx
GRYYcOTjszn5R15xmspRW7Li2tEctrPjTQLq+lvdO0G381ySDNl1X/dThfzzXJ3viDWr8bXl8mLskQCKPbC4pfFujR+H7421tN58
fZh29MmuQ8wt3JrRW6GbuXXXcSXbcfc063nktZBJBt3DkZUH+dVY42kYIg3MxwABkkn0FemWfg6x0G3XU/HUjW+QGi06Mj7RL6b/
APnmp9/m9qYke6/AHWNa1uDW21KZpYrdIUhyMKuWYsF/Svbp1YE+9eUfA3W5ddh16YW6Wtpb+RDbQRDaiJ85IHqc8k9Sa9cusAni
uee52U/hKPOOB9M1Ax568epqfIx2qvKT+XrUmgwtg17J8Nif7Ju2PGbjp/wAV4oST3r2r4bk/wBi3J9bk/8AoC1jX+AuC1O6urKz
vWhe7hWU27iWMsPuuOhHvTdS1O002xmvr5gsES5bPOfbHcnoBVgmvM/E6X3iPXbfw5YFY4rELd3DyKShb+BCBjPrivPi7s2sdzZ6
5pl5o/8AbdvJizWNnJxyoXqCPUelaNldQ39rDe2xJiuEDoSMEg8jIryay0fWrCz8R+HEjMyTRGa2kChEZ5RhlHYc9u2K6fQJ/Edt
Y2Gnvpawx28aRySSzLn5QASFUH8M1bsDRnS+MdVeHU72IWdtFps7QCKct5khX0wQMnsAKsyeMzbatptvqca2dre2X2hw4YukhJwv
Hbj0q3oHhhLDVdV1G+hhkNxcmW3f7zKpyT1HHJrWvNBS68RWHiAS7Ws43jMeM7w2cc9sZqrxEYHhjXptX1XXVeYvaW0qGDcu3bGQ
c5yAccZ5rzjUPFGrS6pJ4rtvtX2OznVI0VSIWtxkMzN03MenWvYj4YtGuNXn86Uf2yqrKFwNuBjKnGeferyaJpyaQuhmIPZiLyij
d19/c9c+tL3dx3JbC8+32kN4qNGs6Bwr4yA3Izgkfkau81WtbO3sbeK0tV2QwqERfQDp1q0vFZgcN8S8jwLq7D+CNG/75kU187Kd
y59Rmvo/4lLu8Aa97WjN+RBr5tsyJLWNh/Eor0cK7JmM9yXjOR3pWU9AMUuOevWhjjg9a9FSJuIDwKc7gg5OPrULHJ+tGeCo6+nv
XRGY7lK4xgjp9K8Xjs5mvb7ys/LcvjHvivZZyBnP+RXgPiDxbdeGPEVzBFDHPDK3mMrZBye4YdOK66dWxlN23OxtxqCdBWsh1Ajl
c1h6D8QfDOqMsV2TYyntJyh/4EP6169ZadHcQrcQYlibkOnzKfxFauuOFnszgTaX0o+6PyqF9H1Jxwgr16LSh/d61cXTFHG0U1im
tjdI8Em8N6tISQAM5rIm8DatNks+M19Kf2auMYpTpa56ZzWixbHyRe58tj4dXWSWc/lSN8NmP+tdjX1D/ZKjnGaQ6SgGGA//AFVS
xJSowPlm48CWVhEZ7ncEXqcFsf8AfINY8DeEYpfLM7R4/iMRxn88/pX12dHjwBt/SsPUPBOi6oMX9lFNnvtwfzHNarFsUqS+yeJ6
doGl6iobTrmK4B7Iw3f98nDfpXQQ+DivDJj6j+lWtU+CWmSFpdJuprJ+oGd65/Q/rWA/h34teGQf7NuzqEK8BQ27p/svyOPTNaPF
uxnrHeJ2sHg4eXnGe3+FT/8ACIQnBKVxFt8WfEOkyC38SaI37sbXdVeNjg9eQV6egr1nwh478OeL3+y2LtBdH/lhKAGOOu0jg4/P
2rjqYiT3ZalCWhy8ng23XouO/H8qwtU8D213GMptdM7XxyPr6ivoFtOGNzgKOvPArnNQvfDun5+3ahbxEcYLgnn2Ga5XV8xShE+V
0abw/ctb6yghlg5Rx9yVB1wfUDqK4/xDFboJ760ber3LDg/LhlDDH5mvoXxPrvw71O1e0u5Gu1PTyozwfUE4r561swurWVkWa2DK
UeXAk+UbQDjggDpWUqlzhqRsc9aHe5kbG1etWZbhizLAoYL/ABE4FVREseAWyBxj1qF1hGSM1k5I5x8ksw+/MiDH8IzVJ7iI8s7y
H64pkjIWAxhc1VK5PHes2MnaaP8AgjA56nJpXu5mJwdo9F4ojs5ZI3lUjCY4J5OfT6UW8KSOUkJUkfLjn5uwPtUMCDex+8c0GQnq
SalaEqSp7daYY6LgN3EijPrTljFPEa5wTSuBGGFW4btouAFYejqCP1p8VpbvjdPsz7E4q7LpMKR+ZHdJLjsMg/kalsBgvLCUYnso
wf70RKH+oqN4dOkJMMrw+gkG4fmP8KtabosepyeSlyIpM8BlPP5GulHw41CQZW9ix7q1K6GotnAyxNF1IZT0ZTkGociu/uPhvrMC
+bHcQSICOckHn2xWQ/gzXAcIkbZ5GHH9aLobicqzZpm5lIZTgg5B9DXRXPhPxFa2I1KSyc2rMyiRMMpK8Hp6ZrnwpORVXuGx64t7
/bVnDrA/1kw2z+0y43H/AIEMN+JqLbxzXLeE777NdPp0p/dXuAM9pV+4fx+6frXWysiZUnB7+3tUks9o+CXiwaN4kbQrl9tpq+EX
PRZ1/wBWfbcMr+VfYm0nqOa/M+O6WKVZopNjoQysOoYcgj6Gv0J8A+KIvGHhey1sMDcEeVcgfwzJw3/fX3h7GvDx1GzU0ejhat1y
m7/aOm/bhpf2uEXhGfI8xfMx/u5z+lWk2S7hE6vsYq20g7WHUHHQ+xrzV9DtPBd9LcaVqllbS6jNJciPVEB3OfvBbgFXUc8Ak4Ha
maAbLxnHceJ/DkzaJrEEzW108OJbed0/vqflmQjo/De9cPso7pnXzPod7/aeltYNqq3kBslzmfevljBwfmzjg8VWGr6JLYpqSahb
G0kyFmMqBCR1AJI5HcV5R4M8H2mseFNV8D65Ky3OjazJJvh4AYhZI22tkMjZJ2tkYq7/AG55uvaVotxYJrsEk7JJ5mnNbvaHH+tJ
I8orxhsYOKHTjfcSkzuI/E3ha5uBaW+rWkszZwiyqScDJ6HsBmsdPHHg+eUQ2uoC5JOMwxySL6feVSKo+G9MPhPxPe+Ghab9K1At
e6fMI9yxMf8AXW7Nj5Rn5kz24rhrbQ7zwpqWpaLqF1rcWlJOZ9Mj0tS0bRzEuyEqpKsjHHJAx0pKnBtjcpHr0uoaUmpLpEl1Et86
CRYGIDshJGVBxnkHpVC61rQ7PWbbw9dXaRajeIZIYWyC4HHB6ZJBwOpxXD+NvDsviZPDfiaLSLmf7DM0F1azALdG2l+Uvw2d6Ebw
Qc85rZT4UWEs+p3Gq6hc6jNewRQW882POtRAS0bI4xllbBz3xz1qfZ07Jtj5pX0Opv8ASrXU7KfTr1BJb3MbRSL6qwwf/rV8A+Kv
DF14S8QXmhXOSYHzHJ/fiblG/EdffNfffhSbW57OWw8SQFNR09/JkmAxFcL/AATRn/aH3h2avNvjr4JOs+Hk8R2EebzSQfMA6vbn
lvqUPzfTNdeDqOnU5HszDEU+ePMt0fFu1Y1JNc5qVqVAuVHB4NdP5KY8yRjjrVcWi3AIPKcgg19CjyEcSp+YVbZtttx/Eahnga3n
aInO08H1FOmPyRgelUUyLIo3Co6WmwJCwpdwqKlpBYmyKduHrVejNAi0GHrShx61UoyaVgsW9+TjPFfYr+Ez4O8JeGfiNpsRk0rV
bOK31mDqFZ8qswHYN0PocHvXxkikkV9fab4x8VJ4Xt/Dv9mWVzp5s1g/es53RlcfMAcA81hVbVjekk73PW/hZ4ltPD2pv8PNf23e
j3+Z9KkkAZQX5MXPGG6qOxyO9eo618MPg/rLGTUtGht5H6vGpiOfqnH6V8ZaMLy90yXwrfMY9S0sfabCTPJQHOAepx1H0r6L8GfE
S38YaOsGqHyNTgIjnA4DMOA/tuPX0Nc9S61R1U7S92Rauv2ZfhlqQMmk3t3D/uSrIB+BGa5i5/ZP07JNlr8yenmQqf5EV3lrI1hc
sLWVoZHYBGDDI9SR357V8z/F/wCLPjaPxfdaBLdzWdvYMqxKhKCVMAiRsdd1RByloiqkYRV2et237KjxOGk8QfID2gwf/Qq0fiF4
H+Fnw++HN3p/i2V764ul3WpyBcmYDCmED7ign5icg96+cj8SfG0EceoeFdRktHVR5sSyOyse5CuWXHtivLdf8Sax4pv5NR8TM97d
Pw0rMQ30A6AD0AreMJXTkzCVSKTSOVBOcgfIuBn+VfqP8Fvij4a8aeHrTSLBU0/UNOgSJ7HP8KDG6P8AvKcc9x3r5K8FfEn4W6X4
Ml8EeJPCzywXfzXN3G4aZ5BnbINwBUrn5QDgfnXksv2bSNda98FalI0EMm+1lkPkzqOo3DONw6cHBqpLn3M4S5dUfsAG70detfCm
m/tN+N7bS4bS90q3ur2NdrXDBgJcdDhDt3evrWdJ+1Z44DkDTLNccYKvx/49WHIzo9pE/9TwvSNO+J+pqE8M+HGtUbo0VsE/8ff/
ABrqYPgV8X9ek87VTFAT3urpAQP91Saqf8IV8ddV5a11dwf725R+pFDfCP42HLHTtQ/GQZ/9Drm5vM0+R19v+yz4ykXMms6ajegk
Y/yFcFq3gzV/BMk8ct+0j2shjf7Mr8EdT24ps3gX4v6V+8uLDVYwOcqC/wD6Cxrc8O6p4gspHj1WZpcffiuVaCfHfbvG1v8Adzk9
qiTe9y4xV9jmNM8aanHd28cV/cunmqCG6Y3DPU13HiiEy/DOzuYeGimuASOoKynv2xXR3XhaLxJrumaTpTWkd1fswC3MYI3KpcfM
o3Anb+dT3Ojzjwj4o8MXCg3Wg6lLlOvySjII9jRGVynFrS58mtqV6crLJ5oJ5DgMP1qtPdxOv+pRG/vLla+sYfhBpV5Y22pLpErJ
dwJOhjZiuHXOMis0+A9Ds5fJfTVtiuWLTA8KOrEt6VaqRexj7KR4J4V8N3XiGaS6urh7TTLXDXVwWIAH91fVj2FeiWl2fHGox+FN
Czp3hrTV8y7l6YiX7xdu7t0Ge9ZHiC/u/FOpQeDvCEJW0RtqhBjcc4MkmP8APal8X6haeENHT4feGW82eVgdQnTkzTdPLBHVVPGO
mavcFojA+InjSPxBfR6ZpS+RpGnL5FrCvQIvfjux5JrzI7yeCfwzX0p4R8O/DrStBhXxLG91qcp3z8MAhPRAQOgHfuatXcfwgQnZ
a3BPoit0/wCBMKrQhpvU+XzuP3sn61Nb201zOlvao7zSMFREBLMT2AHU19AweFdH8XXhsPB+kTx7Th555B5SD1bg/kDmvobwT8Nv
D/guMTwILrUXGHunUZHqIx/CP1PehysEYNnjfgL4Huqx6p42BZjgx2Cnk+nmkf8AoI/E9q+z/DXgQJDE+pxCC3jAEVqgCgKOm4Dg
D2H41kaVqa6TMbhbWOeT+FnzlfpXTjx7L/HZKfo5/wAK5Kjk9jqilHY9AEMSxeQqAR427ccY6Yx6VGbO0e2Fk8EZtwAoiKgpgdBt
6YFcQvj2H/lpZuPo4P8AQVZTx3pR/wBZFMn4A/yNcvJJGuh0l5oej6hFFBeWcMscLb41ZBhWxjI9DimSaHpkggUwKqWxJjRflRWI
xu2jgsOxPTtWOvjfQW+9JIv1Q/0qyni/w+//AC9gf7ysP6VNn1BBc+FNGuoILV4cQxTLO6j/AJbMvI80nJcZ5IJ571hv8PNLlFwL
m5nuBNM9wElKsglbOGYYG8J/CrEgDjFdMniTQZeFvos+5x/OqOreKtP0+EG2YXk8n3I4iCPqzDgD9fQUJS6DuZen6DpXhi1N1rU8
V35eNskkKCQsOmCMsW9AMAdgKwdU16+8QsbeMG3s8/czy3u59Pbp9aw9VvZJVfWvElysMMIz8xwiD0Uf5Jr5Z+IvxtNxHJpHhYtb
2vKtODiST1x/dHvXZTg92ZSaR6544+KmheC4pLLSSl7qY4J6xx/U9z7V8WeJ/FuqeJNQkvtQnaaRz95vT0UdhXN3eoXF25eRiQec
H/PJqkWycmuqMbHJKbY5n71ET3pCTSVqZjjzQ/zHNJ061CzlvlTqTj65oAR2A6cmuw0jwdJLbDWPEMv9n6eRlS3+sl9kX39TXY6H
4Y0zwjpi+JvFsay3ci7rSyft6O4/kDXH65rV3rlydQ1eQhT/AKqBf7vbA7LSvfQeiWot/rSmE6ZoUQsrIcMVPzP7u3euOlVEOFO8
92P9K01sNT1Bj9lt2K9lGBx+J5qCfRtVtyfPtJUx/snH50E3Mk5HQ+9atlrmo2IMcc7iJsBl3HBAIPT8KoFCpww5rc0Lwnr3iWVo
tGtGnWPmSU4WKMeryNhV/E0yky94g8WLrGlpYeQiMsivuA5woI/XNU9C8I6lrkRvmCWOnIcSXlwdsQx2Xu7ey5rrTp/gjwZ89/Mn
iTVV/wCWMeVs4m/2m4MuPwX61xeveKNY8RShr6b90nEcKDZFGPRUHA/AUIs6pvEfh/wiDD4NiNzfYw2pXKjeD38lOiD3+970mnaI
biH/AISzx3cyw2MhLRRk5uLs+iA9E9XPHpmpNM8PaZ4Tso/EHjCMS3co32emNwXHaScdVTuF6t34rjdd1jVNfvW1HVJS7vwq9FVR
0VR0CjsKQj7F+CPiEa7Ya08FvHZWdrJBDb28QwsaYYnJ6sxPLMeSa9WuCD3rwD9nFGXw/rr9M3UI/JGr3p92RWM9zph8JBwR8vOK
glTI9jVkKBwKRwM4/GpNCj5fOB0r2/4cRAaDKR3uX/8AQVrxQ+vX2r3L4cKf+EcLHvcSfyWsK3wlRep2RSoygGWOB6njoPU1bIqK
XyjG6zAFCp3AjIIxzx9K8+xtc5CTxl4ejmWAXJcM4j8xEZog54AL425rV1HWLHSggvHIeUlY40Uu7kf3VGSfrXCxX1rrOoxONOuR
pumt/olrFAQJHH/LRs7VAH8Iz9a29R0zWX8Q2XiaytROq2xha2lcI8ZYnJzyM884p8iKuaFp4msr43MNrFN9rtkLm2kTy5WHbAYg
EH1zWQviXX49d0/Sruyt1+27maNHZ5Iox/E5+7144rRs9E1N9TuPEOoGKO9eDyIIUJZI16/M3BYk9fasfT/CXiG2uLi8m1dFubts
yTJCGkx2VWc/Ko7ACi1h6GlrPih9M8Q2OnOhSzeNpZ5fLd89QqLtB5yMmm+DdZudbvNbmkmaS3jugkCsNuxcHjGAR24NdXbxNBDH
G8jTOgALvjcx9TjA59qytD0KDQjemCR5DfXDXDb8fKW7DHahTQrHREc04KPWod4708MT0BP0pXRJyPxEj3eAvEIH/PhOfyXNfK+h
T+bp0LE5O0c/hX1V47mgHg3XYZ5UjL2FwoDMASfLbpk18ieFnMmmw47KK78M9zGb1OqwDyO1MdQTjrS4dTkDmoySV5HT2rtuQRkd
6MY5zzSseSf503HbOatMLlK7G0kkYFfLHxPQr4kyf4o1P6V9VTAvy1fNHxYhCazbyY4aEfzNdEJGVX4TzCLGea7bw74q1zw7KJdH
vprY9wjHafqp4P4iuGQ1ehbnFbXOO7Wx9RaF8d9QQLF4h023v06GWL9xL/478h/Fa9f0f4h+BNc2rDqDabMf+Wd6mFz7SplfzAr4
Ztn/APr1vQSgD/IqHodEK0kfoRHpk00AurcLcW5582BhIn5rnH41D9nXoP0r4n0fxJrOhyrcaTfT2jgjmJ2T8CBwa9Z0b41+KpWW
11GO21HPAeaLbJ9SybSfxqeZnVGtfQ9+8gfSm/Zga8yufF/iTyWmhW1jBGQNrHH615dffEvxlcMyC8WAAkfuUC/qcmqjNPY6HLl3
PpxrUgbscVk3epaTYDN5eQQ467nAP5V8oXniLXLz/j81C4lz1DSNj8gcVgzSB8luT7nP860uS6x9SXnxC8G2uQb9ZiOMRKzf0xXN
XXxc0CI/6HZTT46FsIP6186MwHeq7y44p8zMnXZ7be/F++mBS2062jB4/eZk/Q8V5nfa7Ld6lHq8ccFncx9GtY1i79Tt6njrXKPc
etU3uu+azk2zCVRvc6u+8QanfMXvLyaYn+/Ix/TOKwZrsdfWsd7ojvXWeBPBeq/EPWJNG0qSOOSKB7h2kOFCIOf1IFc9SaguaQoK
VSXKjl5rv9Kypp92eai1FZYHkhBy6MVOOehx1rGImb7x/WhO6ujGacW4svM+e9VnJNGcKB6cUwnuadzMhYc00D5qVjluaQGgLnU6
RYJqkbQKcSx/PjHVf4se69fpXSaz4NudLhgukjLQzrkSercZHt1H51xWj6nLpWoQX8LBZIXDDPQ47H1BHB9q+3fC+n6R4y8Pf2cp
UWl+hltSeTDInLxnvmFj/wACibP8NYydmawjzJo+MW0yQ9qrSafIo+7XtV94Vn07UpdP1IeRLbyFJBjJABwSB39vWvWl/Z6a+tYr
yy1yKWC5QSRt5JwysMj+KsaleEPiY40ZPY+MDaup5FBt37Cvryb9m/UT01eD/vyw/rVF/wBnTWF+5qtsfrG4/rWSxtH+Yr6vU7Hy
zFYNN8oGH7Z6Gont5IyVZcYr6gf9nzxEhzHqFoccjhx0/Corv4D+KZlBNxZs44zuYfn8tNYuj/ML2FTsfM1rK1pOsq5ypr2rw/rM
V/Eqg/PjkGtCb9n/AMaZBV7Rv+2hH/stbmg/Brxnpd2ss0UDIOu2Uf1FP6zSf2io0qi6FO/jZ7bCnG41XsbNmTbcxhl9QcMK9Nuv
h94jeEKluhP++tZNx4B8YR2siQWeZCOCHTr+dHt6b+0aOnLseL3jSJqhsoDKY05AVsfXpx7Vy/ivw+YwdWtYiitzMmOmf4h7E9a9
UX4ZePY7oXH9mybgc5Dof/Zqtazpt/p+2y1i2aCVk3BZACGU8HkdQehqlVjdcrMuSVndHzIDtIKnBHIPpivSrc2+o6fFqWS0shKy
gdBIOv5ggiuN8RaW2k3WIwfs8uTGfT1U+4/Uc1Y8Jan5F61hN/qr3CjP8Mo+4fx+6frXRurmPL3Ox+yW0CeZKeewHevbfgV4t/sX
xA+iXb7LPVsKgPRbhfuH23DK/lXh3ly3ExabKhTgg9sdqje5l+0R/YmKGJwysvBDKcg/gelYVYc8XFl05cskz9N54ra8j8m7hSdP
7sihhn6EUsMMFvGIbaNIY16KihVH0Ark/BfiNPFXhuy1oEebKmycD+GZPlcfieR7EV1e6vlpXTcWe2rNXRm2+hWFrrd1r9uGS6vY
kinAPyP5f3GK9NwHGfStg1HnFOAzS3HojO1TVbDRdPn1TVJlt7S2XdJI2cAZx25OSas2d3b6haQ31lKJre4QSRyKeGVuQRWV4l8L
6b4rsodO1VpPs0U8c7Ro20SeWc7H9VPeuA8I6rp3g7WdY8D6lfQQ2Ns323TXklVVFvMSWiyTgGN+AOuDWsad43W5DlrY9dKjqaTa
OoqtZ39hqVuLvTrmK6hYkCSJg6kjqMjI4qcsM4FZWsUI5xUMixzI0Eqh0dSrqeQykYIPsRT8bjShADR6Dsfnj8R/Bk/hPxbcaQin
7FJ+/tWP8UT9BnuUOVP0rjGQKBBH17mvuj4z+ET4k8Jvf2Ue6/0nM8eBlnix+8Qfh8wHqPevhyIxQoZ3OT2r6TC1vaQv2PFr0+WV
jF1nTkNusqf6xB0HcVyMhzgegr0JCbhjJL93+lcNqMQt7ghB+7blTXYmYlEilFWdPsL3VrtLHT4jNNKcKo/z0rsLv4ceKdP5v7V4
R/e2sw/McVVyuU4fIpOK6UeGZV4eXn2X/GrK+GB/z0ZvyFF0Byqxq5x0q2llEw/1mDW+PDZA4zS/2BKBU3J5jmntAh4lBFOW2U8+
Yv61utoUwJqP+xrhf4aLhcyfIweCG+mTXVJ431qCNYYfLCoAo+TJwBgZq94b06WHVIJWUkRtuP4V6hPpejalkXNkm4/xAbW/NcVj
OaT1RtTg2rpnluleI/Es2qwaukRY2AMhZE24Qctn1GO1df40t3dBq+hzPDHfxiZDGxX5x95Tj3z+QqxcfDmCUM+l6hJbk/wt868+
/Bq3pulXcWmXnhS/dWuLMC5t2HRkP3sZ54x+lJTi9i3GS3PEbfWNXiuEuo7ycTRncj+Y2QfUHNak8XijxNdLc3n2m/nACh5NzHHp
k9q7/wAPfC+fxFL9uh1C3tYjNjym5kGD83y/yr7BhNrZqqxsqBAOAAO2OcVnUrqLtFF06Ep35mfENpo3ivw5H/adxps5s0wXco2w
Z9Tjiu2s7Hwh4sjSeEiG9A+aJm2buP7w/rX1r/wkdlBGYrlkZSMEHkEHsQa8V8YfDzwZ4hme/wDDVx/Y2onLYhUmF290H3fqv5Vn
Gum/e0NJYdxXuu5wPhv4Map4pu5bS3vbWyljJHlSyEyEeqrtyR7gmug1H9mDxlArGwv7G5x0BZoyfzBFedahJ448GOn9uwSGFD+6
ukJKZ7FZByp/I+1es+Dv2g7yx2WviJG1K1OB5mQJ0H16P+OD71rLnteOplFU9pqx5Fqvwk+KfhwtK2l3DInO+1cSjjv8hz+lcmvi
3xZpJa0kmaJw2WWWJd+enO4Z7V+lvhfxd4W8XQibQL6O4cDLRE7ZU9coefxHHvW/PoWkXknnXVnBNJ03PGrHA9yKyVdrSSNfYRes
Wf/V+hP+Fia/qvy6F4auZQejyhsfXoB+tDad8VdZP7yS30uJuwC7gPwDH9a8+v8A416z4bX/AIm93YTbRyFGT/44QK8T8ZftMX2o
F4dGT7IM8tE7jJ+uensMV5ajN9DslJRPoLxH4csdFtJG8Y+MJNzD5oYeXPtjd/MCvlnXPHGmacZrLS7ia6RmxH5p3EAdOBxkV5zb
Dx18Q7tnsI5pkY/PM7bIl/3pGwo/nXoug+GPDXgm5S41+M+IdQBBSK1YNAp/2jkSPz2AA+tXJKC13IUpSeh6T8BvCur674sj8ca3
KLW204ObeOQ5d5HUruxkHABNdr4tNto3xdWV5d2meM7P7NJIRtUXMY2qf/Qfzrq/C2vaPdywalq981gyqFjtooGjRFHReARSfG6T
w74q+H882m6hE2o6Q6XtqclX3IcMoyByyk8dzisKU5OV2jaUEloHw98X3Hhbwvqmj3flbvDl0ymORiHkhmYmNU65bflRx2r5w+Jv
xB13x/r3/CPaMrXF7eSCERQ/MBzxEh/uryXbuck8AVo+M7q48QeDLT4h6Gdt28P2W9Vc5WZRgnHqRyD7mqOgaba/CXwrPr+t4fxF
qkQLDI3WkMgysIPaWUcyY5VPl6tXWoWdzCT7DdXudI+EnhYaRpjR3Gu3akz3S8kuRglD1CJ92L1OX9K9G/Z7+Cdre2LeP/HFoLmS
+X/QbeYZCxnrMw9W/g9Bz3r5w8G2K+PfE8uv+JrmODTbJ1kk80jErdVhVT1Xj5vReO9fSupfEHWddnXSdAv7m8kIAWK2PlRoo452
BQqj3qKja92I4Rv73Q9r1z4cfCOxQzaxbWlguOrzeV+hYV5rrfw7+GssUcnhrz1kZgfMjbKbQeR86k89AR9araJ4Kt7aUalrhF9f
Hn5sskZ/2d3LH3P4V24jXNRCm1q2aNozNPsLTTbZbSxiWGJOiqOp7k+pPcnmtIHt1p2zHQYFJg+n410CG9T0/OjaMcD2p2D9Kdg+
lICIrmk2DFT/AF4pCBigRUaP2xURT2q8V3Gr9rpj3Byw2qOpNFhmHDavMwVF71V8R+K/D/gOy+0atIJLlh+7t0OXY/TsPeuM+IHx
d0jwnHLpfhtku78ZV5s/u4j7f3m+lfFOu+INS1y8lvb6d5ppTlnc5J/wHtVRjcznUSR3HxB+KOseMrsm4k2W6n93Ah/doP8A2Y15
LI5d9zHJPc0h4NRk1ulY43JsU5pmaUtmm7qYri9PekLooy3FRSShBgcmqbFnOWNMLE0k2/2HpXs3wi8K2t9Pc+LNWQPZaVyiHo83
bOewrxEhOpOa+rI7M+HfgrYSQ8SX7NM3vngfqaUtjSKPHfGHiCTWtVn1K7YtGrFIEJ4J/wABXGx36LL50sfmtnJyap3BuJ5iiqW8
vIAH15/Wut0LwD4l1uI3aW62lin37u7YQwL/AMCbqfZQTTWiIabKg8QygKsNvGmP95ifzNdRoMvjPxG4s9FglkRPvvGAsUYPd3bC
qB7mrPlfDrwmf38r+Kb9P4VzBZKw9f8AlpIP++QapX/ivxf41ZdJ02JltF+5Y2EflwKP9xOD9WyaLj5Teu7bwf4acy+ILseJdTXk
2ts2LVG/6aT/AHpMdwmB71y+teNNf8RQjT4yllp0X+rtLYeTbp/wEYBPucmtqx+Efjy5USjRp3PbzsQxj8XIZvwArcj+BXxFvcfa
UtrdeyeZkD8EBH60rruVyy6I8XmitYgQG86T1HCD+p/lXo2i6JaeD9Jj8Y+JIFnvLjnTbKQce08i/wB0fwjv1rtNO+EEnhbUzqnj
OaGSw06L7TLFGSS5ziONsgffPb0BqhpXhjxT8YdYv9eUKlranarSBvLH92NQo52ryQPajmQKLR47qF7fapeS6trEpmurg7hvySfc
+3oP6VlCN3Yuzgk9zX0ov7OfiW8Jla6Z2Y8t5DL36/Oy8Vpf8Mv6ksmZ9aiC+0Rz/wChUc8R8kman7PClPDGs5wc3kfI/wCude4y
EAZx0rlPh94ET4f6fqGjrdG8Mssc7OV2YJUrjGT6V0tw2CQO1Yyd2dUFZDC+TjFRsxPJqES7twiR5NvUohYD64BpFmSUExnODg47
f4VJQ8jPHb2r3n4eKB4ZQ46zSn9a8AJbr+VY3ij4s+LPAeiw2egJb43sd0kRkPJye4H6VnUi3GyBO2p9ltjvUZUnoK/NG5/aA+Mm
o5EWoNCD2ggRf125rn7nxt8YNXJ8/WNUcN2WVkB/BcVy+xkHtl0P1FmlWBd0rBF7ljgfriuevPGXhXTgft+tWNvjqHuIx/7NX5e3
Gj+O9VbddvdTk95ZWb+ZNVR8O/EspyYAPqapYd9WDrPoj9Hb743fCvT8ifxHayEdod0v/oIP8646+/ac+F9rkW0l5eEf88oNo/N2
Wvh+P4X+Im5bYtXY/hXrRI3yqPwNaLDx7kOrPoj6fv8A9rTQIwRpugXMp7GaZEH5KrfzrgdT/aw8VS5GmaPZWo7GRpJSP1UfpXl8
XwmvOslz+lacXwlTgSzsfwqlQgTz1BuoftH/ABXvciPUo7VT2ggRcfiQTXC6j8UfiFqpP27xFfyBuqiZkH5KQK9KX4T2KkbnY8VY
X4XaYv3ga0UILoQ/aPqeDrqt/dXCvdTyzEnkyOzE/mTX1F4JuUfT4vXArno/hxpUZ3KnTmu20rSU0xBHD0FaK3QcIyT1OkZgffPW
q7MpGMmlboFz7VFnAzkVRuNJwcetDsFGf/1VGX5PPNRlt3I6npVXExsr85H5189/F2Iieyn77CP1NfQbLgeuK8R+LcPmWtmVIzuY
fhWsHqZVPhPA1kweRVuKaPj5sfWq7WzL1IH41CY8HqK6LnGdJA5xxWzG+QM1w0UksRyj4rZttZaPidA47kcGpbA7aHcwGep/z0ro
NGUrfxHvnn61ydjrOnSqFEgRjxh+P/rfrXXaa4e7jePle2D/AIVlJnRB6o9puZlFifXbzXiE8oaVz6sa9Qv7jFi2fSvG5XIZuO5o
pM7K0tiw8i1Vd+KqyXUacu4X6kVnS6rZIfmlB+nNb3ONyL7ydaqPKKyJdcth9wM36Vmya07Z2RgfXmi5m2bkknrVORz61gvqNy/8
W36VVeeV/vuT+NJsm5sySgfeYfnU1hr17o8rz6ZdSW0jo0bNExUlW4KkjsR1Fc3knrTazlFNWZcZuLvFl57vcxYgmoTOT2qtnFaG
nabc6nMY7cABRl3Y7UUepJpKy0JeruysGdjgU5sIMHk1fuTbWO6C3fzn6F8Yz9M84rHLMTk0E2HFxQsuHUkZAIJHrTMU7afSkMWa
RZJ3kiTy0ZiQg52gnIH4V9DfA7xh/Z2o/wBg3lx9mhvHRoZmPEFwh/dy/wC7zsk9Ub2r55A9qtWlxLaTpPFwynI/wNRJXRcZWdz9
JfiJ4fsPFFtb6xYtFaa1D+4urNmCszJxhc/eI/h/vLgjpVf4Wa9c2E8ng7Wg0RJL2hk4w3V4hn1+8o+tcL4W1e5+JHhG1vrKQHVd
IRYrtCgle5t14RsErudMbTk9MHvXVeFtbsNXkuIpkkX7DskU3aNHIh7GGRxnKkfdYkHsRXnV4c8XFnpU7bo7z4o6/feFfBl3q+ls
sd4JIYoWZQ4DSOAflPXjNcxZ+N9W1nS7zRrAQxeKYIi9tvikFtehF3MYQ+0hiOqH7p9RXrmpaBpHjDQ47XV4xc20/lzYUlCGU7kY
YOVOff25q5qug6ZrUUMWox+YbaRZoXUlZI5E6MjjBB7HB5714yjGK5ZLU3bbe54N4c+IF5qOtaXpkUw1KO7yt609uLE2rrjcA5Yr
Iyk4KAZ9DXfW+tahe+OL/wAKWdjELfSoYZbieV2WRvOGR5SBTkDuT3rrx4U8Prd3121nG51IhrmN/mikdRgOYzlQ+OrAZPeqp8Fe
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
"""

INDEX_HTML = r"""<!DOCTYPE html>
<html lang="th">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>HDDCAT — HDD Catalog</title>
<!-- fonts: same families as the Flowbit theme; page falls back to system fonts offline -->
<link rel="preconnect" href="https://fonts.googleapis.com">
<link href="https://fonts.googleapis.com/css2?family=Outfit:wght@400;500;600;700&family=Inter:wght@400;500;600&family=Noto+Sans+Thai:wght@400;500;600;700&display=swap" rel="stylesheet">
<style>
/* ---- design tokens (from Flowbit template :root) - override via theme.css ---- */
:root {
  --color-primary: #6633EE;
  --color-secondary: #030015;
  --color-bg-1: #FBFCFD;
  --color-home-bg: #FFF8F3;
  --color-border: #FFDBBF;
  --color-heading-1: #05011C;
  --color-body-1: #404040;
  --color-title: #26262C;
  --color-title-nav: #26262C;
  --color-white: #fff;
  --color-success: #26CF4B;
  --color-danger: #FF0003;
  --color-warning: #FF8F3C;
  --color-info: #1BA2DB;
  --counter-title: #717383;
  --p-regular: 400; --p-medium: 500; --p-semi-bold: 600; --p-bold: 700;
  --transition: all 0.4s;
  --font-primary: "Outfit", "Noto Sans Thai", -apple-system, sans-serif;
  --font-secondary: "Inter", "Noto Sans Thai", -apple-system, sans-serif;
  --font-body: var(--font-secondary);
  --font-size-b1: 16px;
  --radius-btn: 34px;      /* .rts-btn pill */
  --radius-card: 14px;
  --shadow-card: 0 4px 24px rgba(5, 1, 28, 0.06);
}
* { box-sizing: border-box; margin: 0; padding: 0; }
html { font-size: var(--font-size-b1); }
body {
  font-family: var(--font-body);
  background: var(--color-home-bg);
  color: var(--color-body-1);
  min-height: 100vh;
}
h1,h2,h3,h4 { font-family: var(--font-primary); color: var(--color-heading-1); }

/* ---- buttons (Flowbit .rts-btn style) ---- */
.btn {
  font-family: var(--font-primary); font-weight: var(--p-medium); font-size: 15px;
  letter-spacing: 0.4px; line-height: 1;
  display: inline-flex; align-items: center; gap: 10px;
  padding: 12px 24px; border-radius: var(--radius-btn);
  background: var(--color-primary); color: var(--color-white);
  border: 1px solid var(--color-primary); cursor: pointer;
  transition: var(--transition);
}
.btn:hover { opacity: 0.88; transform: translateY(-1px); }
.btn:disabled { opacity: 0.45; cursor: not-allowed; transform: none; }
.btn.btn-border {
  background: transparent; color: var(--color-primary);
  border: 1px solid rgba(102, 51, 238, 0.4);
}
.btn.btn-border:hover { background: rgba(102, 51, 238, 0.07); }
.btn.btn-border.on { background: var(--color-primary); color: var(--color-white); }

/* ---- controls ---- */
.controls { display: flex; flex-wrap: wrap; gap: 10px; align-items: center; margin: 18px 0 14px; }
input[type=text], select {
  font-family: var(--font-secondary); font-size: 15px; color: var(--color-title);
  background: var(--color-white); border: 1px solid var(--color-border);
  border-radius: 10px; padding: 10px 14px; outline: none;
  transition: var(--transition);
}
input[type=text]:focus, select:focus { border-color: var(--color-primary); }
#q { min-width: 320px; flex: 1; max-width: 480px; }
.hint { font-size: 12.5px; color: var(--counter-title); }

/* ---- table ---- */
.tbl-wrap { background: var(--color-white); border: 1px solid var(--color-border);
  border-radius: var(--radius-card); box-shadow: var(--shadow-card); overflow: clip; }
table { width: 100%; border-collapse: collapse; font-size: 14px; }
thead th {
  font-family: var(--font-primary); font-weight: var(--p-semi-bold); font-size: 13px;
  text-align: left; color: var(--color-heading-1);
  background: var(--color-bg-1); border-bottom: 1px solid var(--color-border);
  padding: 10px 12px; white-space: nowrap; position: sticky; top: 56px;
}
tbody td { padding: 8px 12px; border-bottom: 1px solid rgba(255, 219, 191, 0.45);
  vertical-align: top; }
tbody tr.row { cursor: pointer; transition: background 0.15s; }
tbody tr.row:hover { background: rgba(102, 51, 238, 0.045); }
tbody tr.row.open { background: rgba(102, 51, 238, 0.07); }
td.num, th.num { text-align: right; font-variant-numeric: tabular-nums; }
.clip { max-width: 340px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.muted { color: var(--counter-title); }

.badge { display: inline-block; font-size: 11.5px; font-weight: var(--p-medium);
  border-radius: 20px; padding: 2px 10px; line-height: 1.5; }
.badge.job   { background: rgba(102, 51, 238, 0.10); color: var(--color-primary); }
.badge.asset { background: rgba(27, 162, 219, 0.12); color: var(--color-info); }
.badge.other { background: rgba(113, 115, 131, 0.12); color: var(--counter-title); }
.badge.drive { background: rgba(5, 1, 28, 0.06); color: var(--color-title); }
.badge.cal   { background: rgba(255, 143, 60, 0.14); color: var(--color-warning); }

tr.detail td { background: var(--color-bg-1); padding: 12px 20px 16px; }
.file-list { font-size: 13px; max-height: 340px; overflow: auto; }
.file-list table td { padding: 4px 10px; border-bottom: 1px dashed rgba(255,219,191,0.5); }

/* ---- drive cards ---- */
.cards { display: grid; grid-template-columns: repeat(auto-fill, minmax(280px, 1fr));
  gap: 18px; margin-top: 18px; }
.card { background: var(--color-white); border: 1px solid var(--color-border);
  border-radius: var(--radius-card); box-shadow: var(--shadow-card); padding: 20px; }
.card.danger { border-color: var(--color-danger);
  box-shadow: 0 4px 24px rgba(255, 0, 3, 0.10); }
.card h3 { font-size: 19px; margin-bottom: 2px; }
.card .free-line { font-weight: var(--p-semi-bold); font-size: 14px; margin: 4px 0 8px; }
.card .free-line.ok { color: var(--color-success); }
.card .free-line.warn { color: var(--color-warning); }
.card .free-line.bad { color: var(--color-danger); }
.bar { height: 8px; border-radius: 6px; background: rgba(5, 1, 28, 0.07); overflow: hidden; }
.bar .fill { height: 100%; border-radius: 6px; background: var(--color-primary); }
.card.danger .bar .fill { background: var(--color-danger); }
.card .stats { font-size: 13.5px; color: var(--color-body-1); margin-top: 10px; line-height: 1.75; }
.card .scanned { font-size: 12px; color: var(--counter-title); margin-top: 8px; }
.card-del { display: block; width: fit-content; margin: 10px 0 0 auto; font-size: 12px;
  color: var(--counter-title); background: transparent; border: none; cursor: pointer; padding: 0; }
.card-del:hover { color: var(--color-danger); }
.card-del-confirm { display: flex; align-items: center; justify-content: flex-end; gap: 8px;
  margin-top: 10px; font-size: 12px; color: var(--counter-title); flex-wrap: wrap; }
.card-del-confirm .card-del-yes { font-size: 12px; padding: 5px 14px; border-radius: 20px;
  background: var(--color-danger); color: var(--color-white); border: none; cursor: pointer; }
.card-del-confirm .card-del-no { font-size: 12px; padding: 5px 14px; border-radius: 20px;
  background: transparent; color: var(--color-title); border: 1px solid var(--color-border);
  cursor: pointer; }
.card-del-err { color: var(--color-danger); font-size: 12px; }

/* "go to folder" - only live while the drive is actually plugged in */
.btn-go { font-size: 12px; padding: 4px 12px; border-radius: 20px; cursor: pointer;
  background: transparent; color: var(--color-primary); white-space: nowrap;
  border: 1px solid var(--color-primary); }
.btn-go:hover:not(:disabled) { background: rgba(102, 51, 238, 0.09); }
.btn-go:disabled { color: var(--counter-title); border-color: var(--color-border);
  cursor: not-allowed; opacity: 0.7; }
.btn-go.tiny { font-size: 11px; padding: 2px 9px; }
.go-note { font-size: 12px; margin-left: 8px; color: var(--counter-title); }
.go-note.err { color: var(--color-danger); }
.card-go { display: flex; gap: 8px; align-items: center; margin-top: 10px; flex-wrap: wrap; }
.card-go input { flex: 1 1 150px; min-width: 0; font-size: 12px; padding: 5px 10px;
  border-radius: 20px; border: 1px solid var(--color-border); background: var(--color-white);
  color: var(--color-title); }

/* ---- home dashboard ---- */
.searchbox { position: relative; }
.searchbox .sb-icon { position: absolute; left: 19px; top: 50%; transform: translateY(-50%);
  pointer-events: none; color: var(--counter-title); display: flex; }
.searchbox input { width: 100%; font-family: inherit; font-size: 15.5px;
  color: var(--color-heading-1); background: var(--color-white);
  border: 1px solid var(--color-border); border-radius: var(--radius-btn);
  padding: 15px 20px 15px 50px; box-shadow: var(--shadow-card); outline: none; }
.searchbox input::placeholder { color: var(--counter-title); }
.searchbox input:focus { border-color: var(--color-primary); }
#home-hits { margin-top: 14px; }
#home-hits .dedup-head { margin-top: 0; }
#home-hits tr { cursor: pointer; }

.kpi { background: var(--color-white); border: 1px solid var(--color-border);
  border-radius: var(--radius-card); box-shadow: var(--shadow-card); padding: 17px 20px; }
.kpi-num { font-family: var(--font-primary); font-weight: var(--p-bold);
  font-size: 27px; line-height: 1.15; color: var(--color-heading-1); }
.kpi-num.small { font-size: 19px; padding-top: 6px; }
.kpi-label { font-size: 12.5px; color: var(--counter-title); margin-top: 5px; }

.home-cols { display: grid; grid-template-columns: 1fr 1fr; gap: 16px; align-items: start; }
@media (max-width: 900px) { .home-cols { grid-template-columns: 1fr; } }
.home-panel { background: var(--color-white); border: 1px solid var(--color-border);
  border-radius: var(--radius-card); box-shadow: var(--shadow-card); padding: 19px 22px 12px; }
.home-panel h2 { font-family: var(--font-primary); font-weight: var(--p-semi-bold);
  font-size: 15.5px; margin-bottom: 10px; display: flex; align-items: center; gap: 9px; }
.home-panel h2 .pill { font-family: var(--font-secondary); font-size: 11px;
  font-weight: var(--p-semi-bold); color: var(--color-primary);
  background: rgba(102, 51, 238, 0.09); border-radius: 20px; padding: 3px 9px; }
.home-panel h2 .pill.alert { color: var(--color-danger); background: rgba(255, 0, 3, 0.08); }
.mcp-panel { margin-top: 12px; }
.mcp-row { display: flex; gap: 12px; align-items: center; flex-wrap: wrap; margin-top: 10px; }
.mcp-row code { flex: 1 1 320px; min-width: 0; overflow-x: auto; white-space: nowrap;
  font-size: 12.5px; padding: 10px 12px; border-radius: 10px;
  background: var(--color-bg); border: 1px solid var(--color-border); color: var(--color-title); }
#mcp-msg:empty { display: none; }
#mcp-msg { margin-top: 10px; }
#mcp-msg.err { color: var(--color-danger); }

.mini-row { display: flex; align-items: center; gap: 12px; padding: 11px 0;
  border-top: 1px solid rgba(5, 1, 28, 0.06); }
.mini-row.click { cursor: pointer; }
.mini-row.click:hover .mini-name { color: var(--color-primary); }
.mini-row:first-of-type { border-top: none; }
.mini-name { flex: 1; min-width: 0; font-weight: var(--p-medium); font-size: 13.5px;
  color: var(--color-title); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.mini-meta { font-size: 12px; color: var(--counter-title); white-space: nowrap; }
.mini-meta.bad { color: var(--color-danger); font-weight: var(--p-semi-bold); }
.mini-meta.warn { color: var(--color-warning); font-weight: var(--p-medium); }
.mini-bar { width: 74px; height: 6px; border-radius: 3px; flex: none;
  background: rgba(5, 1, 28, 0.08); overflow: hidden; }
.mini-bar i { display: block; height: 100%; background: var(--color-primary); }
.mini-bar.warn i { background: var(--color-warning); }
.mini-bar.bad i { background: var(--color-danger); }
.home-note { font-size: 12.5px; color: var(--counter-title); padding: 4px 0 10px; }

/* first run - nothing scanned yet */
.home-first { max-width: 560px; margin: 8vh auto; text-align: center; }
.home-first .cat { color: var(--color-primary); opacity: .9; }
.home-first h1 { font-family: var(--font-primary); font-weight: var(--p-bold);
  font-size: 25px; margin: 14px 0 8px; color: var(--color-heading-1); }
.home-first p { font-size: 14px; color: var(--counter-title); line-height: 1.75; margin-bottom: 22px; }

/* ---- reclaim space tab ---- */
.rc-hero { display: grid; grid-template-columns: repeat(auto-fit, minmax(230px, 1fr));
  gap: 14px; margin-bottom: 20px; }
.rc-hero .kpi-num { color: var(--color-primary); }
.rc-sec { margin-bottom: 26px; }
.rc-sec > h2 { font-family: var(--font-primary); font-weight: var(--p-semi-bold);
  font-size: 18px; margin-bottom: 4px; }
.rc-sec > .desc { font-size: 13px; color: var(--counter-title); margin-bottom: 12px;
  line-height: 1.7; }
.rc-card { background: var(--color-white); border: 1px solid var(--color-border);
  border-radius: var(--radius-card); box-shadow: var(--shadow-card); overflow: hidden; }
.rc-rule { display: flex; align-items: center; gap: 12px; padding: 13px 18px;
  border-top: 1px solid rgba(5, 1, 28, 0.06); cursor: pointer; }
.rc-rule:first-child { border-top: none; }
.rc-rule:hover { background: rgba(102, 51, 238, 0.03); }
.rc-rule-main { flex: 1; min-width: 0; }
.rc-rule-label { font-weight: var(--p-medium); font-size: 14px; color: var(--color-title); }
.rc-rule-note { font-size: 12px; color: var(--counter-title); margin-top: 2px; }
.rc-rule-size { font-family: var(--font-primary); font-weight: var(--p-semi-bold);
  font-size: 15px; color: var(--color-heading-1); white-space: nowrap; }
.rc-rule-files { font-size: 12px; color: var(--counter-title); white-space: nowrap;
  min-width: 92px; text-align: right; }
.tier { font-size: 11px; font-weight: var(--p-semi-bold); border-radius: 20px;
  padding: 3px 10px; white-space: nowrap; }
.tier.safe { color: #0f7b33; background: rgba(38, 207, 75, 0.14); }
.tier.review { color: #9a5b00; background: rgba(255, 143, 60, 0.16); }
.rc-detail { padding: 0 18px 16px; }
.rc-actions { display: flex; gap: 10px; flex-wrap: wrap; margin: 12px 0 0; }
.rc-actions .btn { padding: 8px 18px; font-size: 13px; }
a.btn { text-decoration: none; display: inline-flex; align-items: center; }
.rc-filters { display: flex; gap: 10px; flex-wrap: wrap; align-items: center;
  margin-bottom: 12px; }
.rc-filters select, .rc-filters input { font-family: inherit; font-size: 13.5px;
  color: var(--color-title); background: var(--color-white);
  border: 1px solid var(--color-border); border-radius: var(--radius-btn);
  padding: 9px 14px; outline: none; }
.rc-filters label { font-size: 13px; color: var(--counter-title); }
.rc-toggle { display: inline-flex; border: 1px solid var(--color-border);
  border-radius: var(--radius-btn); overflow: hidden; }
.rc-toggle button { font-family: inherit; font-size: 13px; padding: 9px 16px;
  border: none; background: var(--color-white); color: var(--color-title); cursor: pointer; }
.rc-toggle button.on { background: var(--color-primary); color: var(--color-white); }
.rc-badge-dup { font-size: 11px; font-weight: var(--p-semi-bold); color: var(--color-primary);
  background: rgba(102, 51, 238, 0.09); border-radius: 20px; padding: 2px 8px;
  white-space: nowrap; }
.rc-bar { display: flex; align-items: center; gap: 12px; padding: 9px 0;
  border-top: 1px solid rgba(5, 1, 28, 0.06); }
.rc-bar:first-child { border-top: none; }
.rc-bar-name { width: 150px; font-size: 13px; color: var(--color-title); flex: none; }
.rc-bar-track { flex: 1; height: 9px; border-radius: 5px; background: rgba(5, 1, 28, 0.07);
  overflow: hidden; }
.rc-bar-track i { display: block; height: 100%; background: var(--color-primary); }
.rc-bar-val { width: 150px; text-align: right; font-size: 12.5px; color: var(--counter-title);
  flex: none; white-space: nowrap; }
.rc-copied { font-size: 12.5px; color: var(--color-success); align-self: center; }

.rc-plan { border-top: 1px solid rgba(5,1,28,.06); padding: 14px 18px; }
.rc-plan:first-child { border-top: none; }
.rc-plan-head { display: flex; align-items: baseline; gap: 10px; flex-wrap: wrap;
  margin-bottom: 8px; }
.rc-plan-drive { font-family: var(--font-primary); font-weight: var(--p-semi-bold);
  font-size: 14.5px; color: var(--color-heading-1); }
.rc-plan-pct { font-size: 12.5px; color: var(--counter-title); }
.rc-plan-pct b { color: var(--color-success); font-weight: var(--p-semi-bold); }
.rc-move { display: flex; align-items: center; gap: 10px; padding: 7px 0;
  font-size: 13px; flex-wrap: wrap; }
.rc-move-folder { flex: 1; min-width: 220px; color: var(--color-title);
  overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.rc-move-size { font-weight: var(--p-semi-bold); color: var(--color-heading-1);
  white-space: nowrap; }
.rc-move-to { font-size: 12px; color: var(--color-primary); background: rgba(102,51,238,.09);
  border-radius: 20px; padding: 3px 10px; white-space: nowrap; }
.rc-move-when { font-size: 12px; color: var(--counter-title); white-space: nowrap; }
.rc-short { font-size: 12.5px; color: #9a5b00; background: rgba(255,143,60,.12);
  border-radius: 8px; padding: 8px 12px; margin-top: 6px; }
.rc-dest { display: flex; gap: 10px; flex-wrap: wrap; margin-bottom: 12px; }
.rc-dest span { font-size: 12.5px; color: var(--counter-title);
  border: 1px solid var(--color-border); border-radius: 20px; padding: 5px 12px;
  background: var(--color-white); }
.rc-dest b { color: var(--color-heading-1); }
.rc-verdict { font-size: 11px; font-weight: var(--p-semi-bold); border-radius: 20px;
  padding: 3px 10px; white-space: nowrap; }
.rc-verdict.copy { color: #0f7b33; background: rgba(38,207,75,.14); }
.rc-verdict.partial { color: #9a5b00; background: rgba(255,143,60,.16); }
.rc-verdict.split { color: var(--color-primary); background: rgba(102,51,238,.09); }
.rc-sides { font-size: 12.5px; color: var(--counter-title); margin-top: 4px; }

/* ---- panels (scan / dedup) ---- */

.panel { background: var(--color-white); border: 1px solid var(--color-border);
  border-radius: var(--radius-card); box-shadow: var(--shadow-card);
  padding: 24px; margin-top: 18px; max-width: 760px; }
.panel h2 { font-size: 22px; margin-bottom: 6px; }
.panel p.desc { font-size: 13.5px; color: var(--counter-title); margin-bottom: 16px; }
.form-row { display: flex; gap: 10px; flex-wrap: wrap; margin-bottom: 12px; }
.form-row input[type=text] { flex: 1; min-width: 240px; }
.progress-box { margin-top: 16px; padding: 14px 18px; border-radius: 10px;
  background: var(--color-bg-1); border: 1px dashed var(--color-border);
  font-size: 14px; display: none; }
.progress-box.show { display: block; }
.progress-box .big { font-family: var(--font-primary); font-size: 20px;
  font-weight: var(--p-semi-bold); color: var(--color-primary); }
.progress-box.err { border-color: var(--color-danger); color: var(--color-danger); }
/* ---- cat loader (replaces old .spin) ---- */
.cat-loader { position: relative; display: inline-block; color: var(--color-primary);
  vertical-align: -4px; margin-right: 6px; }
.cat-loader svg { display: block; animation: breathe 2.2s ease-in-out infinite;
  transform-origin: 50% 100%; }
@keyframes breathe { 0%, 100% { transform: scale(1, 1); } 50% { transform: scale(1.02, .95); } }
.zz { position: absolute; font-weight: 700; color: var(--color-primary); opacity: 0;
  animation: zfloat 2s infinite; line-height: 1; }
@keyframes zfloat { 0% { opacity: 0; transform: translateY(5px); } 25% { opacity: .9; }
  70% { opacity: .4; } 100% { opacity: 0; transform: translateY(-14px); } }
.big .z1 { font-size: 14px; right: -4px;  top: -4px;  animation-delay: 0s; }
.big .z2 { font-size: 18px; right: -16px; top: -10px; animation-delay: .65s; }
.big .z3 { font-size: 23px; right: -30px; top: -16px; animation-delay: 1.3s; }
.small .z1 { font-size: 8px;  right: -2px; top: -3px; animation-delay: 0s; }
.small .z2 { font-size: 10px; right: -9px; top: -6px; animation-delay: .65s; }
.small .z3 { font-size: 12px; right: -17px; top: -9px; animation-delay: 1.3s; }
.cat-loader.big { display: block; width: fit-content; margin: 0 auto 12px; vertical-align: initial; }

/* ---- dedup results ---- */
.dedup-head { font-family: var(--font-primary); font-size: 17px;
  font-weight: var(--p-semi-bold); color: var(--color-heading-1); margin: 20px 0 10px; }
.dedup-head .save { color: var(--color-success); }
details.dgroup { background: var(--color-white); border: 1px solid var(--color-border);
  border-radius: 10px; margin-bottom: 8px; overflow: hidden; }
details.dgroup summary { cursor: pointer; padding: 10px 16px; font-size: 14px;
  display: flex; gap: 12px; align-items: baseline; flex-wrap: wrap; }
details.dgroup summary::marker { color: var(--color-primary); }
details.dgroup .fname { font-weight: var(--p-medium); color: var(--color-title);
  overflow-wrap: anywhere; }
details.dgroup .meta { font-size: 12.5px; color: var(--counter-title); white-space: nowrap; }
details.dgroup .waste { color: var(--color-success); font-weight: var(--p-medium); }
details.dgroup ul { list-style: none; padding: 4px 18px 12px; font-size: 13px; }
details.dgroup li { padding: 3px 0; overflow-wrap: anywhere; }

/* ---- drive plug-in toasts ---- */
#drive-toasts { position: fixed; top: 68px; right: 20px; z-index: 50;
  display: flex; flex-direction: column; gap: 10px; max-width: 360px; }
.toast { background: var(--color-white); border: 1px solid var(--color-primary);
  border-radius: var(--radius-card); box-shadow: var(--shadow-card);
  padding: 14px 16px; animation: toast-in 0.3s ease-out; }
@keyframes toast-in { from { opacity: 0; transform: translateX(30px); }
  to { opacity: 1; transform: none; } }
.toast .t-title { font-family: var(--font-primary); font-weight: var(--p-semi-bold);
  color: var(--color-heading-1); font-size: 15px; margin-bottom: 2px;
  overflow-wrap: anywhere; }
.toast .t-sub { font-size: 12.5px; color: var(--counter-title); margin-bottom: 10px; }
.toast .t-actions { display: flex; gap: 8px; }
.toast .btn { padding: 8px 18px; font-size: 14px; }

#file-hits { margin-top: 22px; }
#file-hits .dedup-head { margin-top: 0; }
.readonly-note { font-size: 12.5px; color: var(--counter-title); margin-top: 14px; }

/* ---- update banner (docked under the topbar) ---- */
.update-banner { display: flex; align-items: center; gap: 14px; padding: 10px 24px;
  background: rgba(102, 51, 238, 0.08); border-bottom: 1px solid rgba(102, 51, 238, 0.18); }
.update-banner[hidden] { display: none; }
.update-banner .ub-icon { font-size: 18px; }
.update-banner .ub-text { flex: 1; font-size: 13.5px; color: var(--color-heading-1); }
.update-banner .ub-actions { display: flex; align-items: center; gap: 12px; flex-shrink: 0; }
.update-banner .ub-actions .btn { padding: 7px 16px; font-size: 13px; }
.update-banner .ub-skip { font-size: 12.5px; color: var(--counter-title);
  text-decoration: underline; cursor: pointer; white-space: nowrap; }

/* ================= macOS window layout ================= */
:root { --color-home-bg: #F6F6F8; --color-border: #E3E3E8; --color-bg-1: #FAFAFB;
  --radius-card: 10px; --radius-btn: 8px; --shadow-card: none; --counter-title: #6E6E73; }
[hidden] { display: none !important; }
body { font-size: 14px; }
.sidebar { position: fixed; inset: 0 auto 0 0; width: 220px; display: flex; flex-direction: column;
  padding: 14px 10px 10px; background: #ECEAF1; border-right: 1px solid #D8D6DE; z-index: 20;
  user-select: none; -webkit-user-select: none; }
html.in-shell .sidebar { padding-top: 46px; }   /* room for the traffic lights */
.brand { display: flex; align-items: center; gap: 9px; padding: 0 10px 16px; }
.brand-mark { width: 26px; height: 26px; border-radius: 7px; display: inline-flex;
  align-items: center; justify-content: center; background: var(--color-primary); }
.brand-mark svg { width: 18px; }
.brand-word { font-family: var(--font-primary); font-size: 16px; font-weight: var(--p-medium);
  color: var(--color-heading-1); }
.brand-word b { color: var(--color-primary); font-weight: var(--p-bold); }
.side-h { font-size: 11px; font-weight: var(--p-semi-bold); color: var(--counter-title); padding: 0 10px 6px; }
.tab-btn, .side-drive { display: flex; align-items: center; gap: 10px; width: 100%; border: none;
  background: transparent; font: inherit; font-size: 13px; color: #1D1D1F; text-align: left;
  padding: 7px 10px; border-radius: 7px; cursor: pointer; }
.tab-btn svg { color: var(--color-primary); flex: none; }
.tab-btn:hover, .side-drive:hover { background: rgba(5, 1, 28, 0.05); }
.tab-btn.active { background: #DAD6E4; font-weight: var(--p-semi-bold); }
.side-drives { flex: 1; min-height: 0; overflow-y: auto; margin-top: 22px; }
.side-drive { padding: 5px 10px; }
.side-drive svg { color: var(--counter-title); flex: none; }
.side-drive span { flex: 1; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.side-drive i { width: 6px; height: 6px; border-radius: 3px; background: #AEAEB2; flex: none; }
.side-drive i.bad { background: #D70015; }
.side-foot { display: flex; align-items: center; gap: 6px; padding-top: 8px; }
.side-foot .tab-btn { flex: 1; width: auto; }
#version-chip { border: none; background: transparent; font: inherit; font-size: 11px;
  color: var(--counter-title); cursor: pointer; padding: 6px; }
#version-chip:hover, #version-chip.vc-available { color: var(--color-primary); }

.app-main { margin-left: 220px; }
.toolbar { position: sticky; top: 0; z-index: 10; height: 56px; display: flex; align-items: center;
  gap: 12px; padding: 0 16px 0 24px; background: rgba(251, 251, 252, 0.92);
  -webkit-backdrop-filter: blur(14px); backdrop-filter: blur(14px); border-bottom: 1px solid var(--color-border); }
.tb-head { flex: 1; min-width: 0; }
#tb-title { font-family: var(--font-primary); font-weight: var(--p-bold); font-size: 15px; color: var(--color-heading-1); }
#tb-sub { font-size: 11px; color: var(--counter-title); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
.tb-search { display: flex; align-items: center; gap: 7px; width: 240px; height: 28px; padding: 0 8px;
  background: #EFEFF2; border-radius: 7px; color: var(--counter-title); }
.tb-search:focus-within { box-shadow: 0 0 0 3px rgba(102, 51, 238, 0.3); }
.tb-search #q { flex: 1; width: 0; min-width: 0; border: none; background: transparent; outline: none; font: inherit;
  font-size: 13px; color: var(--color-title); }
.tb-search kbd { font: inherit; font-size: 11px; color: #AEAEB2; }
body[data-tab=home] .tb-search, body[data-tab=settings] .tb-search { display: none; }
main { max-width: 1100px; margin: 0 auto; padding: 18px 24px 60px; }
section.view { display: none; }
section.view.active { display: block; }

.btn { font-family: inherit; font-size: 13px; font-weight: var(--p-semi-bold); letter-spacing: 0;
  padding: 7px 16px; border-radius: 7px; justify-content: center; }
.btn:hover { transform: none; }
.btn.btn-border { background: var(--color-white); color: #1D1D1F; border-color: #D2D2D7; }
.btn.btn-border:hover { background: #F4F4F6; }
input[type=text], select { font-size: 13px; padding: 6px 10px; border-radius: 7px; border-color: #D2D2D7; }
.seg { display: inline-flex; background: #E9E9ED; border-radius: 8px; padding: 2px; }
.seg button { border: none; background: transparent; font: inherit; font-size: 12px; color: #1D1D1F;
  padding: 4px 18px; border-radius: 6px; cursor: pointer; }
.seg button.on { background: var(--color-white); font-weight: var(--p-semi-bold); box-shadow: 0 1px 3px rgba(0,0,0,.12); }
.col { max-width: 764px; margin: 0 auto; }
.col > * + * { margin-top: 18px; }

/* home */
.hero { position: relative; display: flex; align-items: center; min-height: 230px; margin: -18px -24px 0; padding: 18px 28px; }
.hero-copy { position: relative; z-index: 1; width: 520px; max-width: 100%; }
.hero h1 { font-weight: var(--p-bold); font-size: 38px; line-height: 1.3; }
.hero h1 b { display: block; color: var(--color-primary); }
.hero p { color: var(--counter-title); margin: 6px 0 12px; }
.hero img { position: absolute; top: 0; right: 0; height: 100%; width: 62%; object-fit: cover; object-position: center;
  -webkit-mask-image: linear-gradient(90deg, transparent, #000 32%), linear-gradient(0deg, transparent, #000 14%);
  -webkit-mask-composite: source-in; mask-image: linear-gradient(90deg, transparent, #000 32%), linear-gradient(0deg, transparent, #000 14%);
  mask-composite: intersect; }
.hero .searchbox input { border-radius: 10px; padding: 12px 16px 12px 46px; font-size: 14px; border-color: #D2D2D7; }
.stats { display: grid; grid-template-columns: repeat(4, 1fr); margin: 16px 0; background: var(--color-white);
  border: 1px solid var(--color-border); border-radius: var(--radius-card); }
.stats > div { padding: 14px 22px; }
.stats > div + div { border-left: 1px solid var(--color-border); }
.stats b { display: block; font-family: var(--font-primary); font-size: 32px; line-height: 1.25;
  color: var(--color-primary); font-variant-numeric: tabular-nums; }
.stats span { font-size: 12px; color: var(--counter-title); }
.home-cols { grid-template-columns: minmax(0, 2fr) minmax(0, 1fr); }
.home-side > * + * { margin-top: 16px; }
.home-panel h2 { font-size: 14px; }
#home-space .mini-row { padding: 15px 0; }
#home-space .mini-name { flex: 0 0 120px; }
#home-space .mini-bar { flex: 1; width: auto; }
#home-space .mini-meta { min-width: 84px; text-align: right; }
.clean-card { background: #17102E; border-radius: var(--radius-card); padding: 18px 22px; color: #C9C7D6; }
.clean-card span { display: block; font-size: 12px; font-weight: var(--p-semi-bold); color: #B9A4FF; }
.clean-card b { display: block; font-family: var(--font-primary); font-size: 22px; color: #fff; margin-top: 4px; }
.clean-card p { font-size: 13px; margin: 6px 0 14px; }
.clean-card button { font: inherit; font-size: 13px; font-weight: var(--p-semi-bold); border: none; border-radius: 7px;
  background: #fff; color: var(--color-secondary); padding: 8px 18px; cursor: pointer; }
.home-side .mini-row .mini-meta:nth-child(2) { display: none; }

/* library table */
.controls { margin: 0 0 12px; }
#lib-stats { margin-left: auto; }
tbody tr:nth-child(even) { background: #F4F4F6; }
thead th { font-size: 11px; color: var(--counter-title); background: var(--color-white); }
tbody td { border-bottom: none; }

/* drives */
#drive-cards { grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 12px; margin-top: 0; }
.card.danger { border-color: var(--color-border); box-shadow: none; }
.card-head { display: flex; align-items: flex-start; gap: 14px; margin-bottom: 14px; }
.card-ic { width: 44px; height: 44px; flex: none; border-radius: 10px; background: #EDE8FD; color: var(--color-primary);
  display: inline-flex; align-items: center; justify-content: center; }
.card-ic svg { width: 24px; height: 24px; stroke-width: 1.3; }
.card-name { flex: 1; min-width: 0; }
.card .card-name h3 { font-size: 16px; overflow-wrap: anywhere; }
.card .card-name .scanned { margin-top: 0; }
.card .free-line { margin: 0; font-size: 13px; white-space: nowrap; }
.card .free-line.ok { color: var(--counter-title); }
.stats-line { display: flex; justify-content: space-between; gap: 10px; font-size: 13px; margin-top: 12px; }
.btn-go { border-radius: 7px; border-color: #D2D2D7; color: #1D1D1F; }
.card-del { color: #D70015; }

/* scan + settings */
.panel { margin-top: 0; max-width: none; padding: 20px 22px; }
.col .panel { margin-top: 18px; }
.vol-box { background: #F3F0FD; border: 1.5px solid #BFB0F5; border-radius: 14px; padding: 24px; text-align: center; }
#scan-vols { display: flex; justify-content: center; flex-wrap: wrap; gap: 8px; margin-top: 12px; }
.vol { font: inherit; font-size: 13px; border: 1px solid #D2D2D7; border-radius: 7px; background: #fff; padding: 7px 16px; cursor: pointer; }
.field { display: flex; align-items: center; gap: 12px; margin-bottom: 12px; }
.field span { width: 84px; flex: none; font-size: 13px; }
.field input { flex: 1; min-width: 0; }
.field-foot { display: flex; align-items: center; justify-content: space-between; gap: 12px; padding-left: 96px; }
.group-h { font-size: 13px; }
.col > .group { margin-top: 8px; }
.group { background: var(--color-white); border: 1px solid var(--color-border); border-radius: var(--radius-card); padding: 0 22px; }
.row-set { display: flex; align-items: center; justify-content: space-between; gap: 12px; padding: 14px 0; }
.row-set + .row-set { border-top: 1px solid var(--color-border); }
.row-set code { overflow-wrap: anywhere; font-size: 12.5px; }
.switch { appearance: none; -webkit-appearance: none; width: 40px; height: 24px; border-radius: 12px; background: #D2D2D7;
  position: relative; cursor: pointer; flex: none; }
.switch::after { content: ""; position: absolute; top: 2px; left: 2px; width: 20px; height: 20px; border-radius: 10px;
  background: #fff; transition: left .2s; }
.switch:checked { background: var(--color-primary); }
.switch:checked::after { left: 18px; }

/* reclaim */
.rc-tabs { margin-bottom: 16px; }
.rc-hero { margin-bottom: 14px; }
.rc-filters select, .rc-filters input, .rc-toggle, .rc-toggle button { border-radius: 7px; }

@media (max-width: 1100px) {
  .home-cols { grid-template-columns: minmax(0, 1fr); }
  #drive-cards { grid-template-columns: minmax(0, 1fr); }
  .hero-copy { width: 420px; }
}
@media (max-width: 760px) {
  .sidebar { width: 62px; }
  .sidebar .tab-btn span, .side-drives, .brand-word, .side-h, #version-chip, .tb-search kbd { display: none; }
  .app-main { margin-left: 62px; }
  .tb-search { width: 150px; }
  .stats { grid-template-columns: repeat(2, 1fr); }
  .hero img { display: none; }
}
</style>
<link rel="stylesheet" href="/theme.css">
</head>
<body data-tab="home">

<aside class="sidebar">
  <div class="brand">
      <span class="brand-mark" aria-hidden="true">
        <svg width="22" height="16" viewBox="0 0 32 22" fill="#fff"><rect x="2" y="16.5" width="28" height="3.5" rx="1.75" opacity=".45"/><path d="M6.3 16.5c-1.9 0-3.3-1.3-3.3-3 0-.9.6-1.6 1.4-1.9C5.3 8 8.6 5.4 12.6 5.4c2.3 0 4.4.85 5.9 2.2l.5-2.3c.07-.33.5-.42.7-.15l1.6 2.1c.5-.1 1-.1 1.5-.02l1.7-2c.22-.26.64-.15.7.18l.4 2.35c1.3.9 2.1 2.3 2.1 3.9 0 1.4-.63 2.68-1.66 3.58.04.15.06.3.06.47 0 .95-.83 1.72-1.85 1.72H6.3z"/></svg>
      </span>
      <span class="brand-word">HDD<b>CAT</b></span>
  </div>
  <nav class="tabs">
    <div class="side-h">คลัง</div>
    <button class="tab-btn active" data-tab="home"><svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M2 7 L8 2 L14 7 L14 14 L2 14 Z"/></svg><span>หน้าแรก</span></button>
    <button class="tab-btn" data-tab="library"><svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M1.5 4 L6 4 L7.5 5.5 L14.5 5.5 L14.5 13 L1.5 13 Z"/></svg><span>คลังงาน</span></button>
    <button class="tab-btn" data-tab="drives"><svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M2 5 L14 5 L14 11 L2 11 Z M11 8 L12 8"/></svg><span>ไดรฟ์</span></button>
    <button class="tab-btn" data-tab="scan"><svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M8 2 L8 10 M4.5 7 L8 10.5 L11.5 7 M2.5 14 L13.5 14"/></svg><span>สแกน</span></button>
    <button class="tab-btn" data-tab="reclaim"><svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 4.5 L13 4.5 M6 4.5 L6 2.5 L10 2.5 L10 4.5 M4.5 4.5 L5 14 L11 14 L11.5 4.5"/></svg><span>เคลียร์พื้นที่</span></button>
  </nav>
  <div class="side-drives"><div class="side-h">ไดรฟ์</div><div id="side-drives"></div></div>
  <div class="side-foot">
    <button class="tab-btn" data-tab="settings"><svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M2 5 L14 5 M2 11 L14 11 M10 3 L10 7 M6 9 L6 13"/></svg><span>ตั้งค่า</span></button>
    <button id="version-chip" title="กดเพื่อเช็คอัปเดต">v{{VERSION}}</button>
  </div>
</aside>
<div class="app-main">
<header class="toolbar">
  <div class="tb-head"><div id="tb-title">หน้าแรก</div><div id="tb-sub"></div></div>
  <label class="tb-search">
    <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" aria-hidden="true"><circle cx="11" cy="11" r="7"/><path d="M20 20l-3.5-3.5"/></svg>
    <input type="search" id="q" placeholder="ค้นหาไฟล์ทุกไดรฟ์" autocomplete="off" spellcheck="false"><kbd>⌘F</kbd>
  </label>
  <button class="btn" id="topbar-scan">สแกนไดรฟ์</button>
</header>
<div id="update-banner" class="update-banner" hidden>
  <span class="ub-icon" aria-hidden="true">🐈</span>
  <span class="ub-text" id="ub-text"></span>
  <span class="ub-actions" id="ub-actions">
    <button class="btn" id="ub-apply">อัปเดตเลย</button>
    <button class="btn btn-border" id="ub-dismiss">ปิด</button>
    <a href="#" class="ub-skip" id="ub-skip">ไม่ต้องเช็คอีก</a>
  </span>
</div>
<div id="drive-toasts"></div>

<main>

<!-- ================= HOME (app dashboard) ================= -->
<section class="view active" id="view-home">

  <!-- first run: no drives in the catalog yet -->
  <div class="home-first" id="home-first" hidden>
    <div class="cat" id="home-first-cat"></div>
    <h1>ยังไม่มีไดรฟ์ในคลัง</h1>
    <p>สแกนไดรฟ์แรกเพื่อเริ่มต้น — HDDCAT จะจำว่าไฟล์ไหนอยู่ไดรฟ์ลูกไหน<br>
       แล้วค้นเจอได้แม้ไดรฟ์จะถอดไปวางบนชั้นแล้ว</p>
    <button class="btn" id="home-first-scan">สแกนไดรฟ์แรก</button>
  </div>

  <div id="home-dash" hidden>
    <div class="hero">
      <div class="hero-copy">
        <h1>ไฟล์ทุกชิ้น<b>ค้นเจอในที่เดียว</b></h1>
        <p>ค้นได้ทุกไดรฟ์ แม้ไม่ได้เสียบอยู่</p>
        <div class="searchbox">
          <span class="sb-icon"><svg width="18" height="18" viewBox="0 0 24 24" fill="none"
            stroke="currentColor" stroke-width="2" stroke-linecap="round"><circle cx="11" cy="11" r="7"/><path d="M20 20l-3.5-3.5"/></svg></span>
          <input type="text" id="home-q" autocomplete="off" spellcheck="false"
                 placeholder="ค้นหาชื่อไฟล์ เช่น interview_A001.mov">
        </div>
      </div>
      <img src="/hero.jpg" alt="">
    </div>
    <div id="home-hits"></div>

    <div class="stats">
      <div><b id="kpi-files">0</b><span>ไฟล์ที่ค้นได้</span></div>
      <div><b id="kpi-size">0B</b><span>ขนาดรวมในคลัง</span></div>
      <div><b id="kpi-drives">0</b><span>ไดรฟ์ในคลัง</span></div>
      <div><b id="home-connected">0</b><span>เสียบอยู่ตอนนี้</span></div>
    </div>

    <div class="home-cols">
      <div class="home-panel">
        <h2>พื้นที่ไดรฟ์ <span class="pill" id="home-space-pill" hidden></span></h2>
        <div id="home-space"></div>
      </div>
      <div class="home-side">
        <div class="clean-card">
          <span>เคลียร์พื้นที่</span>
          <b id="clean-title">ดูว่าอะไรกินที่</b>
          <p>ดูไฟล์ขยะ ไฟล์ซ้ำ และแผนย้ายของ</p>
          <button id="home-clean">ดูแผนเคลียร์ →</button>
        </div>
        <div class="home-panel">
          <h2>สแกนล่าสุด</h2>
          <div id="home-recent"></div>
        </div>
      </div>
    </div>
  </div>
</section>

<!-- ================= LIBRARY ================= -->
<section class="view" id="view-library">
  <div class="controls">
    <select id="f-drive"><option value="">ทุกไดรฟ์</option></select>
    <select id="f-type">
      <option value="">ทุกประเภท</option>
      <option value="job">job (งาน)</option>
      <option value="asset">asset (ใช้ร่วม)</option>
      <option value="other">other</option>
    </select>
    <span class="hint" id="lib-stats"></span>
    <div class="seg">
      <button class="btn-border on" id="sort-client">ลูกค้า → วันที่</button>
      <button class="btn-border" id="sort-size">ขนาด</button>
    </div>
  </div>
  <div class="tbl-wrap">
    <table>
      <thead><tr>
        <th>งาน</th><th>ลูกค้า</th><th>ไดรฟ์</th><th class="num">ปีไฟล์</th>
        <th class="num">ไฟล์</th><th class="num">ขนาด</th>
      </tr></thead>
      <tbody id="lib-body"><tr><td colspan="6" class="muted">กำลังโหลดข้อมูล...</td></tr></tbody>
    </table>
  </div>
  <div id="file-hits"></div>
</section>

<!-- ================= DRIVES ================= -->
<section class="view" id="view-drives">
  <div class="cards" id="drive-cards"></div>
</section>

<!-- ================= SCAN ================= -->
<section class="view" id="view-scan">
  <div class="col">
    <div class="vol-box">
      <b>ไดรฟ์ที่เสียบอยู่ตอนนี้</b>
      <div id="scan-vols"><span class="hint">ยังไม่พบไดรฟ์ — เสียบ HDD แล้วรอสักครู่</span></div>
    </div>
    <div class="panel">
      <label class="field"><span>ตำแหน่ง</span>
        <input type="text" id="scan-path" list="volumes" placeholder="/Volumes/..." autocomplete="off"></label>
      <datalist id="volumes"></datalist>
      <label class="field"><span>ชื่อไดรฟ์</span>
        <input type="text" id="scan-label" placeholder="เช่น WD-4TB-01" autocomplete="off"></label>
      <div class="field-foot"><span class="hint">ใช้ชื่อเดิม = เขียนทับข้อมูลเก่าของไดรฟ์ลูกนั้น</span>
        <button class="btn" id="scan-btn">เริ่มสแกน</button></div>
      <div class="progress-box" id="scan-progress"></div>
    </div>
    <div class="home-panel" id="scan-recent-panel" hidden>
      <h2>สแกนล่าสุด</h2>
      <div id="scan-recent"></div>
    </div>
  </div>
</section>

<!-- ================= RECLAIM SPACE ================= -->
<section class="view" id="view-reclaim">

  <div class="rc-hero">
    <div class="kpi"><div class="kpi-num" id="rc-kpi-junk">—</div>
      <div class="kpi-label">ลบ cache/ขยะได้</div></div>
    <div class="kpi"><div class="kpi-num" id="rc-kpi-big">—</div>
      <div class="kpi-label">ไฟล์ใหญ่ที่ไม่ถูกแตะนาน</div></div>
    <div class="kpi"><div class="kpi-num small" id="rc-kpi-top">—</div>
      <div class="kpi-label">ชนิดไฟล์ที่กินที่สุด</div></div>
  </div>

  <div class="seg rc-tabs">
    <button class="on" data-pane="big">ใหญ่และเก่า</button>
    <button data-pane="junk">Cache / ขยะ</button>
    <button data-pane="dup">ไฟล์ซ้ำ</button>
    <button data-pane="plan">แผนย้ายของ</button>
  </div>

  <!-- 1. junk -->
  <div class="rc-sec" data-pane="junk" hidden>
    <h2>ของที่ลบได้ (cache / ไฟล์ขยะ)</h2>
    <p class="desc">โปรแกรมตัดต่อสร้างไฟล์พวกนี้ขึ้นมาใหม่ได้เอง —
      <span class="tier safe">ลบได้</span> คือสร้างใหม่ได้แน่นอน ·
      <span class="tier review">ดูก่อน</span> คือหน้าตาเหมือนขยะแต่ลบแล้วมีอะไรหาย
      <br>หมายเหตุ: <code>.DS_Store</code> / <code>Thumbs.db</code> ไม่อยู่ในนี้
      เพราะ HDDCAT ข้ามไม่เก็บเข้า catalog ตั้งแต่ตอนสแกน</p>
    <div class="rc-card" id="rc-junk"></div>
  </div>

  <!-- 2. big + old -->
  <div class="rc-sec" data-pane="big">
    <h2>ใหญ่และไม่ได้แตะมานาน</h2>
    <p class="desc">เรียงตาม “ลบแล้วคืนพื้นที่ได้เท่าไหร่” (ขนาด × อายุ) —
      ไฟล์ที่วันที่แก้ไขเชื่อไม่ได้จะถูกกันออกจากรายการนี้<span id="rc-stale"></span></p>
    <div class="rc-filters">
      <div class="rc-toggle">
        <button id="rc-mode-file" class="on">รายไฟล์</button>
        <button id="rc-mode-folder">รายโฟลเดอร์งาน</button>
      </div>
      <label>ขนาดอย่างน้อย</label>
      <select id="rc-gb">
        <option value="0.5">500 MB</option>
        <option value="1" selected>1 GB</option>
        <option value="5">5 GB</option>
        <option value="50">50 GB</option>
      </select>
      <label>ไม่ถูกแตะเกิน</label>
      <select id="rc-years">
        <option value="1">1 ปี</option>
        <option value="2">2 ปี</option>
        <option value="3" selected>3 ปี</option>
        <option value="5">5 ปี</option>
      </select>
      <select id="rc-drive"><option value="">ทุกไดรฟ์</option></select>
    </div>
    <div id="rc-big"></div>
  </div>

  <!-- 3. where did the space go -->
  <div class="rc-sec" data-pane="big">
    <h2>พื้นที่หายไปไหน</h2>
    <p class="desc">แยกตามชนิดไฟล์ เลือกดูเฉพาะไดรฟ์ได้</p>
    <div class="rc-filters">
      <select id="rc-type-drive"><option value="">ทุกไดรฟ์รวมกัน</option></select>
    </div>
    <div class="rc-card" style="padding: 8px 18px 14px" id="rc-bytype"></div>
  </div>

  <!-- 4. move plan (Phase 3) -->
  <div class="rc-sec" data-pane="plan" hidden>
    <h2>แผนย้ายของ</h2>
    <p class="desc">ไดรฟ์ไหนใกล้เต็ม ควรย้ายงานเก่าก้อนไหนไปไดรฟ์ไหน — เลือกเฉพาะโฟลเดอร์ที่นิ่งแล้ว
      (ไฟล์ใหม่สุดเก่ากว่า 1 ปี) จะได้ไม่ไปยุ่งกับงานที่ยังทำอยู่
      <br>⚠️ ที่ว่างที่ใช้คำนวณเป็นค่า<b>จากตอนสแกนล่าสุด ไม่ใช่ค่าสด</b> · ย้ายเสร็จแล้วต้อง
      <b>สแกนใหม่ทั้งไดรฟ์ต้นทางและปลายทาง</b> ไม่งั้นแคตตาล็อกจะยังจำที่เดิม</p>
    <div class="rc-filters">
      <label>อยากให้ทุกไดรฟ์เหลือที่ว่างอย่างน้อย</label>
      <select id="rc-target">
        <option value="10">10%</option>
        <option value="15" selected>15%</option>
        <option value="20">20%</option>
        <option value="25">25%</option>
      </select>
      <a class="btn btn-border" id="rc-plan-dl" href="/api/reclaim/export?kind=moveplan&target=15"
         download>ดาวน์โหลดแผน (.md)</a>
    </div>
    <div id="rc-moveplan"></div>
  </div>

  <!-- 5. consolidate -->
  <div class="rc-sec" data-pane="dup" hidden>
    <h2>งานเดียวกันอยู่หลายไดรฟ์</h2>
    <p class="desc">โฟลเดอร์งานชื่อเดียวกันที่อยู่หลายไดรฟ์ — ดูให้ว่าเป็น
      <b>สำเนาซ้ำ</b> (เก็บลูกเดียวพอ) หรือ <b>งานถูกแบ่ง</b> (ควรรวมไว้ลูกเดียว)
      โดยเทียบว่าไฟล์ข้างในซ้อนทับกันกี่ %</p>
    <button class="btn btn-border" id="rc-consol-btn">ตรวจหา (ใช้เวลาสักครู่)</button>
    <div id="rc-consol"></div>
  </div>

  <!-- 6. duplicates (moved in from the old tab) -->
  <div class="rc-sec" data-pane="dup" hidden>
    <h2>ไฟล์ซ้ำข้ามไดรฟ์</h2>
    <p class="desc">เทียบจากชื่อไฟล์ + ขนาดที่ตรงกันเป๊ะใน catalog (ไม่ได้อ่านเนื้อไฟล์
      เพราะไดรฟ์อาจไม่ได้เสียบอยู่) — แปลว่า “แทบจะแน่ใจว่าไฟล์เดียวกัน” ไม่ใช่ “พิสูจน์แล้ว”</p>
    <div class="panel" style="margin-top: 0">
      <div class="form-row">
        <select id="dedup-min">
          <option value="1048576">ขนาด ≥ 1 MB</option>
          <option value="10485760" selected>ขนาด ≥ 10 MB</option>
          <option value="104857600">ขนาด ≥ 100 MB</option>
          <option value="1073741824">ขนาด ≥ 1 GB</option>
        </select>
        <button class="btn" id="dedup-btn">ค้นหาไฟล์ซ้ำ</button>
      </div>
      <div class="progress-box" id="dedup-progress"></div>
    </div>
    <div id="dedup-results"></div>
  </div>
</section>

<!-- ================= SETTINGS ================= -->
<section class="view" id="view-settings">
  <div class="col">
    <h2 class="group-h">ทั่วไป</h2>
    <div class="group">
      <label class="row-set"><span>ตรวจหาเวอร์ชันใหม่อัตโนมัติ</span>
        <input type="checkbox" class="switch" id="set-update"></label>
      <div class="row-set"><span>HDDCAT v{{VERSION}}</span>
        <button class="btn btn-border" id="set-check">เช็คตอนนี้</button></div>
    </div>
    <div class="home-panel mcp-panel" id="mcp-panel" hidden>
      <h2>ถามคลังนี้จาก AI ผู้ช่วย <span class="pill" id="mcp-state"></span></h2>
      <p class="home-note" style="margin:0 0 12px">ถ้าคุณใช้ <b>Claude</b> อยู่แล้ว ต่อได้ในขั้นตอนเดียว
        แล้วถามเป็นภาษาคนได้เลยว่า “ไดรฟ์ไหนใกล้เต็ม” หรือ “งานลูกค้ารายนี้อยู่ไดรฟ์ไหน” —
        ทุกอย่างรันในเครื่องคุณ ไม่มีอะไรถูกส่งออกไปไหน</p>
      <div class="mcp-row">
        <code id="mcp-cmd">…</code>
        <button class="btn btn-border" id="mcp-copy">คัดลอกคำสั่ง</button>
      </div>
      <div class="mcp-row" id="mcp-desktop-row" hidden>
        <span class="home-note">ใช้ Claude Desktop อยู่ ตั้งค่าให้อัตโนมัติได้เลย (สำรองไฟล์เดิมไว้ให้)</span>
        <button class="btn" id="mcp-desktop">ตั้งค่าให้ Claude Desktop</button>
      </div>
      <div id="mcp-msg" class="home-note"></div>
    </div>
    <h2 class="group-h">คลังข้อมูล</h2>
    <div class="group"><div class="row-set"><code>{{DB}}</code></div></div>
  </div>
</section>

</main>
</div>

<script>
"use strict";
const $ = id => document.getElementById(id);
const esc = s => String(s ?? "").replace(/[&<>"']/g,
  c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const NO_CLIENT = "(no client)";
const HDDCAT_VERSION = "{{VERSION}}";
const api = async (path, opts) => {
  /* no-store: these answers go stale the moment a drive is unplugged or a scan
     finishes, and a heuristically cached GET shows a drive that isn't there */
  const r = await fetch(path, Object.assign({cache: "no-store"}, opts));
  return r.json();
};

/* ---------- go to folder ----------
   The catalog knows [drive, relpath] but not where that drive is right now, so
   every "เปิดโฟลเดอร์" button stays dead until /api/volumes says the drive is
   reachable. MOUNTED is refreshed by the same 4s poll that shows drive toasts. */
let MOUNTED = {};

/* library buckets that aren't real folders on disk (mirrors folder_to_relpath) */
function folderToRel(folder) {
  if (!folder || folder === "(root)") return "";
  return folder.endsWith("/(loose files)") ? folder.slice(0, -"/(loose files)".length) : folder;
}

function goBtn(drive, relpath, text, cls) {
  const on = Object.prototype.hasOwnProperty.call(MOUNTED, drive);
  return `<button class="btn-go${cls ? " " + cls : ""}" data-go-drive="${esc(drive)}"
    data-go-rel="${esc(relpath ?? "")}" ${on ? "" : "disabled"}
    title="${on ? "เปิดใน Finder" : "เสียบไดรฟ์ " + esc(drive) + " ก่อน"}"
    >${esc(text || "เปิดโฟลเดอร์")}</button>`;
}

/* buttons rendered while a drive was unplugged (or vice versa) catch up here */
function refreshGoButtons() {
  document.querySelectorAll("[data-go-drive]").forEach(b => {
    const drive = b.dataset.goDrive;
    const on = Object.prototype.hasOwnProperty.call(MOUNTED, drive);
    b.disabled = !on;
    b.title = on ? "เปิดใน Finder" : "เสียบไดรฟ์ " + drive + " ก่อน";
  });
}

function goNote(btn, msg, isErr) {
  btn.parentNode.querySelectorAll(".go-note").forEach(n => n.remove());
  const n = document.createElement("span");
  n.className = "go-note" + (isErr ? " err" : "");
  n.textContent = msg;
  btn.after(n);
  setTimeout(() => n.remove(), 4000);
}

/* capture phase: a drive card's own click handler jumps to the library, and it
   sits between this button and document - we have to win the race */
document.addEventListener("click", async e => {
  const btn = e.target.closest("[data-go-drive]");
  if (!btn || btn.disabled) return;
  e.stopPropagation();
  e.preventDefault();
  btn.disabled = true;
  const res = await api("/api/reveal", {method: "POST",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({drive: btn.dataset.goDrive, relpath: btn.dataset.goRel})});
  btn.disabled = false;
  if (!res.ok) { goNote(btn, res.error || "เปิดไม่สำเร็จ", true); return; }
  if (!res.exact) goNote(btn, "ไม่เจอโฟลเดอร์นั้นแล้ว — เปิดโฟลเดอร์แม่ให้แทน");
}, true);

/* ---------- cat loader (replaces old .spin) ---------- */
const CAT_SM = '<span class="cat-loader small"><svg width="26" height="18" viewBox="0 0 32 22" fill="currentColor"><rect x="2" y="16.5" width="28" height="3.5" rx="1.75" opacity=".35"/><path d="M6.3 16.5c-1.9 0-3.3-1.3-3.3-3 0-.9.6-1.6 1.4-1.9C5.3 8 8.6 5.4 12.6 5.4c2.3 0 4.4.85 5.9 2.2l.5-2.3c.07-.33.5-.42.7-.15l1.6 2.1c.5-.1 1-.1 1.5-.02l1.7-2c.22-.26.64-.15.7.18l.4 2.35c1.3.9 2.1 2.3 2.1 3.9 0 1.4-.63 2.68-1.66 3.58.04.15.06.3.06.47 0 .95-.83 1.72-1.85 1.72H6.3z"/></svg><span class="zz z1">z</span><span class="zz z2">z</span><span class="zz z3">z</span></span>';
const CAT_LG = '<span class="cat-loader big"><svg width="64" height="44" viewBox="0 0 32 22" fill="currentColor"><rect x="2" y="16.5" width="28" height="3.5" rx="1.75" opacity=".35"/><path d="M6.3 16.5c-1.9 0-3.3-1.3-3.3-3 0-.9.6-1.6 1.4-1.9C5.3 8 8.6 5.4 12.6 5.4c2.3 0 4.4.85 5.9 2.2l.5-2.3c.07-.33.5-.42.7-.15l1.6 2.1c.5-.1 1-.1 1.5-.02l1.7-2c.22-.26.64-.15.7.18l.4 2.35c1.3.9 2.1 2.3 2.1 3.9 0 1.4-.63 2.68-1.66 3.58.04.15.06.3.06.47 0 .95-.83 1.72-1.85 1.72H6.3z"/></svg><span class="zz z1">z</span><span class="zz z2">z</span><span class="zz z3">z</span></span>';

/* ---------- tabs ---------- */
document.querySelectorAll(".tab-btn").forEach(b => b.addEventListener("click", () => {
  document.querySelectorAll(".tab-btn").forEach(x => x.classList.toggle("active", x === b));
  document.querySelectorAll("section.view").forEach(v =>
    v.classList.toggle("active", v.id === "view-" + b.dataset.tab));
  history.replaceState(null, "", "#" + b.dataset.tab);
  document.body.dataset.tab = b.dataset.tab;
  showToolbar();
  window.scrollTo(0, 0);
  if (b.dataset.tab === "reclaim") ensureReclaimLoaded();
}));
/* toolbar title + subtitle: one per tab, filled in as data arrives */
const TITLES = {home: "คลังไฟล์ของคุณ", library: "คลังงาน", drives: "ไดรฟ์",
  scan: "สแกนไดรฟ์", reclaim: "เคลียร์พื้นที่", settings: "ตั้งค่า"};
const SUBS = {home: "", library: "", drives: "",
  scan: "อ่านรายชื่อไฟล์เข้าคลัง ไม่แก้ไขไฟล์ในไดรฟ์",
  reclaim: "HDDCAT ไม่ลบไฟล์ให้ — ชี้เป้าและทำรายการให้ตรวจก่อนลบเอง",
  settings: "การอัปเดต และการต่อ AI ผู้ช่วย"};
function showToolbar() {
  const tab = document.body.dataset.tab;
  $("tb-title").textContent = TITLES[tab];
  $("tb-sub").textContent = SUBS[tab];
}
function setSub(tab, text) { SUBS[tab] = text; showToolbar(); }
function gotoTab(name) { document.querySelector(`.tab-btn[data-tab=${name}]`).click(); }

/* ---------- library ---------- */
let ROWS = [];             // all smart-depth rows from /api/folders
let sortMode = "client";

function cmpClient(a, b) {
  const na = a.client === NO_CLIENT ? 1 : 0, nb = b.client === NO_CLIENT ? 1 : 0;
  if (na !== nb) return na - nb;
  const ca = a.client.toLowerCase(), cb = b.client.toLowerCase();
  if (ca !== cb) return ca < cb ? -1 : 1;
  const da = a.dsort ? [0, ...a.dsort] : [1, 0, 0, 0];
  const db = b.dsort ? [0, ...b.dsort] : [1, 0, 0, 0];
  for (let i = 0; i < 4; i++) if (da[i] !== db[i]) return da[i] - db[i];
  return b.size - a.size;
}

let rowsLoaded = false;

function renderLib() {
  if (!rowsLoaded) return;   // keep the loading row; re-rendered when data lands
  const q = $("q").value.trim().toLowerCase();
  const fd = $("f-drive").value, ft = $("f-type").value;
  let rows = ROWS.filter(r =>
    (!fd || r.drive === fd) && (!ft || r.type === ft) &&
    (!q || r.client.toLowerCase().includes(q) || r.job.toLowerCase().includes(q)));
  rows = rows.slice().sort(sortMode === "size" ? (a, b) => b.size - a.size : cmpClient);
  const totalSize = rows.reduce((s, r) => s + r.size, 0);
  $("lib-stats").textContent =
    `${rows.length.toLocaleString()} รายการ · ${rows.reduce((s, r) => s + r.count, 0).toLocaleString()} ไฟล์ · ${human(totalSize)}`;
  const body = $("lib-body");
  if (!rows.length) {
    body.innerHTML = `<tr><td colspan="6" class="muted">ไม่มีรายการที่ตรงกับตัวกรอง</td></tr>`;
    return;
  }
  body.innerHTML = rows.map((r, i) => `
    <tr class="row" data-i="${i}" data-drive="${esc(r.drive)}" data-folder="${esc(r.folder)}">
      <td class="clip" title="${esc(r.job)}">${esc(r.job)}</td>
      <td class="clip" title="${esc(r.client)}">${r.client === NO_CLIENT ? '<span class="muted">—</span>' : esc(r.client)}</td>
      <td>${esc(r.drive)}</td>
      <td class="num muted">${esc(r.myear)}</td>
      <td class="num">${r.count.toLocaleString()}</td>
      <td class="num">${esc(r.size_human)}</td>
    </tr>`).join("");
}

function human(n) {
  n = Number(n) || 0;
  for (const u of ["B", "KB", "MB", "GB", "TB"]) {
    if (Math.abs(n) < 1024) return u === "B" ? `${n.toFixed(0)}B` : `${n.toFixed(1)}${u}`;
    n /= 1024;
  }
  return `${n.toFixed(1)}PB`;
}

/* row click -> expand file list */
$("lib-body").addEventListener("click", async e => {
  const tr = e.target.closest("tr.row");
  if (!tr) return;
  const next = tr.nextElementSibling;
  if (next && next.classList.contains("detail")) { next.remove(); tr.classList.remove("open"); return; }
  document.querySelectorAll("tr.detail").forEach(x => x.remove());
  document.querySelectorAll("tr.row.open").forEach(x => x.classList.remove("open"));
  tr.classList.add("open");
  const det = document.createElement("tr");
  det.className = "detail";
  det.innerHTML = `<td colspan="6">${CAT_SM}กำลังโหลดไฟล์...</td>`;
  tr.after(det);
  const res = await api(`/api/files?drive=${encodeURIComponent(tr.dataset.drive)}&folder=${encodeURIComponent(tr.dataset.folder)}`);
  if (!res.ok) { det.innerHTML = `<td colspan="6">โหลดไม่สำเร็จ: ${esc(res.error)}</td>`; return; }
  const drive = tr.dataset.drive;
  const rows = res.rows.map(f => `
    <tr><td class="clip" style="max-width:560px" title="${esc(f.relpath)}">${esc(f.relpath)}</td>
    <td class="muted">${esc(f.ext)}</td><td class="num">${esc(f.size_human)}</td>
    <td class="num muted">${esc(f.mdate)}</td>
    <td class="num">${goBtn(drive, f.relpath, "เปิด", "tiny")}</td></tr>`).join("");
  det.innerHTML = `<td colspan="6"><div class="file-list">
    <div class="hint" style="margin-bottom:6px;display:flex;align-items:center;gap:10px;flex-wrap:wrap">
      <span>${res.rows.length.toLocaleString()} ไฟล์${res.truncated ? " (แสดง 1,000 แรก)" : ""} ใน ${esc(tr.dataset.folder)}</span>
      ${goBtn(drive, folderToRel(tr.dataset.folder), "เปิดโฟลเดอร์นี้")}
    </div>
    <table>${rows}</table></div></td>`;
});

/* live filter + debounced server filename search */
$("q").addEventListener("input", () => {
  if ($("q").value && document.body.dataset.tab !== "library") gotoTab("library");
});
document.addEventListener("keydown", e => {
  if (!(e.metaKey || e.ctrlKey) || e.key.toLowerCase() !== "f") return;
  e.preventDefault();
  const tab = document.body.dataset.tab;
  if (tab === "settings") gotoTab("library");
  (tab === "home" && !$("home-dash").hidden ? $("home-q") : $("q")).focus();
});
let debounceT = null;
$("q").addEventListener("input", () => {
  renderLib();
  clearTimeout(debounceT);
  const kw = $("q").value.trim();
  if (kw.length < 2) { $("file-hits").innerHTML = ""; return; }
  debounceT = setTimeout(async () => {
    const res = await api(`/api/search?q=${encodeURIComponent(kw)}`);
    if (!res.ok || !res.rows.length) { $("file-hits").innerHTML = ""; return; }
    $("file-hits").innerHTML = `
      <div class="dedup-head">ไฟล์ที่ชื่อตรงกับ "${esc(kw)}" — ${res.truncated
        ? `แสดง ${res.rows.length.toLocaleString()} จาก ${(res.total || 0).toLocaleString()} ไฟล์ (เรียงตามไดรฟ์ - ค้นให้แคบลงเพื่อเห็นไดรฟ์ท้าย ๆ)`
        : `${res.rows.length.toLocaleString()} ไฟล์`}</div>
      <div class="tbl-wrap"><table><tbody>
      ${res.rows.map(f => `<tr>
        <td><span class="badge drive">${esc(f.drive)}</span></td>
        <td class="clip" style="max-width:640px" title="${esc(f.relpath)}">${esc(f.relpath)}</td>
        <td class="num">${esc(f.size_human)}</td>
        <td class="num muted">${esc(f.mdate)}</td>
        <td class="num">${goBtn(f.drive, f.relpath, "เปิด", "tiny")}</td></tr>`).join("")}
      </tbody></table></div>`;
  }, 350);
});
["f-drive", "f-type"].forEach(id => $(id).addEventListener("change", renderLib));
$("sort-client").addEventListener("click", () => setSort("client"));
$("sort-size").addEventListener("click", () => setSort("size"));
function setSort(m) {
  sortMode = m;
  $("sort-client").classList.toggle("on", m === "client");
  $("sort-size").classList.toggle("on", m === "size");
  renderLib();
}

async function loadFolders() {
  const res = await api("/api/folders");
  if (!res.ok) {
    $("lib-body").innerHTML = `<tr><td colspan="6">โหลดไม่สำเร็จ: ${esc(res.error)}</td></tr>`;
    return;
  }
  ROWS = res.rows;
  rowsLoaded = true;
  setSub("library", `${ROWS.length.toLocaleString()} งาน · ` +
    `${ROWS.reduce((t, r) => t + r.count, 0).toLocaleString()} ไฟล์ · ` +
    `${human(ROWS.reduce((t, r) => t + r.size, 0))} — คลิกแถวเพื่อดูไฟล์ข้างใน`);
  renderLib();
}

/* ---------- drives ---------- */
/* ---------- home dashboard ---------- */
$("topbar-scan").addEventListener("click", () => gotoTab("scan"));
$("home-clean").addEventListener("click", () => gotoTab("reclaim"));
$("home-first-scan").addEventListener("click", () => gotoTab("scan"));
$("home-first-cat").innerHTML = CAT_LG;

function relTime(ts) {
  if (!ts) return "—";
  const s = Math.max(0, Date.now() / 1000 - ts);
  if (s < 90) return "เมื่อครู่";
  if (s < 3600) return `${Math.round(s / 60)} นาทีที่แล้ว`;
  if (s < 86400) return `${Math.round(s / 3600)} ชั่วโมงที่แล้ว`;
  if (s < 86400 * 30) return `${Math.round(s / 86400)} วันที่แล้ว`;
  return new Date(ts * 1000).toLocaleDateString("th-TH");
}

/* free-space class shared with the drives tab: <15% red, <30% amber */
function freeClass(pct) { return pct === null ? "" : pct < 15 ? "bad" : pct < 30 ? "warn" : "ok"; }

let homeStatsAnimated = false;
function renderConnected() {
  const el = $("home-connected");
  if (el) el.textContent = Object.keys(MOUNTED).length.toLocaleString();
}

function renderHomeStats(drives) {
  const dash = $("home-dash"), first = $("home-first");
  if (!drives.length) { dash.hidden = true; first.hidden = false; return; }
  first.hidden = true; dash.hidden = false;

  const totalFiles = drives.reduce((s, d) => s + d.files, 0);
  const totalBytes = drives.reduce((s, d) => s + d.bytes, 0);

  renderConnected();

  /* count-up once per session, then just set the numbers */
  const setNums = e => {
    $("kpi-drives").textContent = Math.round(drives.length * e).toLocaleString();
    $("kpi-files").textContent = Math.round(totalFiles * e).toLocaleString();
    $("kpi-size").textContent = human(totalBytes * e);
  };
  if (homeStatsAnimated) { setNums(1); }
  else {
    homeStatsAnimated = true;
    const dur = 900, start = performance.now(), easeOut = t => 1 - Math.pow(1 - t, 3);
    (function frame(now) {
      const e = easeOut(Math.min(1, (now - start) / dur));
      setNums(e);
      if (e < 1) requestAnimationFrame(frame);
    })(performance.now());
  }

  /* --- drive space: the ones that need attention first --- */
  const withSpace = drives.filter(d => d.total_bytes);
  const scored = withSpace.map(d => ({d, pct: d.free_bytes / d.total_bytes * 100}))
                          .sort((a, b) => a.pct - b.pct);
  const low = scored.filter(x => x.pct < 15).length;
  const pill = $("home-space-pill");
  if (low) { pill.hidden = false; pill.className = "pill alert"; pill.textContent = `${low} ลูกใกล้เต็ม`; }
  else { pill.hidden = false; pill.className = "pill"; pill.textContent = "ยังมีที่ว่างพอ"; }

  $("clean-title").textContent = low ? `${low} ไดรฟ์ใกล้เต็ม` : "ดูว่าอะไรกินที่";
  const space = $("home-space");
  if (!scored.length) {
    space.innerHTML = `<div class="home-note">ยังไม่มีข้อมูลพื้นที่ว่าง — ข้อมูลจะขึ้นหลังสแกนตอนเสียบไดรฟ์อยู่</div>`;
  } else {
    space.innerHTML = scored.slice(0, 8).map(({d, pct}) => {
      const cls = freeClass(pct);
      return `<div class="mini-row click" data-drive="${esc(d.label)}">
        <span class="mini-name" title="${esc(d.label)}">${esc(d.label)}</span>
        <span class="mini-bar ${cls}"><i style="width:${(100 - pct).toFixed(1)}%"></i></span>
        <span class="mini-meta ${cls === "ok" ? "" : cls}">${cls === "bad" ? "⚠ " : ""}ว่าง ${esc(d.free_human)}</span>
      </div>`;
    }).join("") +
    (scored.length > 8 ? `<div class="home-note">และอีก ${scored.length - 8} ไดรฟ์ — ดูทั้งหมดในแท็บ “ไดรฟ์”</div>` : "");
  }

  /* --- most recently scanned --- */
  const recent = drives.slice().sort((a, b) => (b.last_scanned || 0) - (a.last_scanned || 0)).slice(0, 6);
  $("home-recent").innerHTML = recent.map(d => `<div class="mini-row click" data-drive="${esc(d.label)}">
      <span class="mini-name" title="${esc(d.label)}">${esc(d.label)}</span>
      <span class="mini-meta">${d.files.toLocaleString()} ไฟล์ · ${esc(d.bytes_human)}</span>
      <span class="mini-meta">${relTime(d.last_scanned)}</span>
    </div>`).join("");

  /* jump straight into that drive's library view */
  document.querySelectorAll("#home-space .mini-row, #home-recent .mini-row").forEach(r =>
    r.addEventListener("click", () => {
      gotoTab("library");
      $("f-drive").value = r.dataset.drive;
      renderLib();
    }));
}

/* --- ต่อ AI: บอกคำสั่งที่ถูกต้องให้เลย ไม่ต้องให้ใครไปเดา path ใน .app --- */
async function loadMcpPanel() {
  const box = $("mcp-panel");
  const res = await api("/api/mcp-setup");
  if (!res.ok) return;
  box.hidden = false;
  $("mcp-cmd").textContent = res.cli_command;
  const pill = $("mcp-state");
  if (res.desktop_configured) { pill.textContent = "ต่อ Claude Desktop แล้ว"; pill.hidden = false; }
  else pill.hidden = true;
  $("mcp-desktop-row").hidden = !(res.desktop_installed && !res.desktop_configured);
}
$("mcp-copy").addEventListener("click", e =>
  copyLines([$("mcp-cmd").textContent], e.target));
$("mcp-desktop").addEventListener("click", async e => {
  const btn = e.target, msg = $("mcp-msg");
  btn.disabled = true; msg.className = "home-note"; msg.textContent = "กำลังตั้งค่า…";
  const r = await api("/api/mcp-setup", {method: "POST",
    headers: {"Content-Type": "application/json"}, body: "{}"});
  btn.disabled = false;
  if (!r.ok) { msg.className = "home-note err"; msg.textContent = r.error; return; }
  msg.textContent = "ตั้งค่าแล้ว — ปิดแล้วเปิด Claude Desktop ใหม่ จากนั้นลองถามว่า “ไดรฟ์ไหนใกล้เต็ม”"
    + (r.others && r.others.length ? " · MCP อื่นที่มีอยู่ยังอยู่ครบ" : "");
  loadMcpPanel();
});

/* --- home file search (same endpoint as the library's filename search) --- */
let homeSearchT = null;
$("home-q").addEventListener("input", () => {
  clearTimeout(homeSearchT);
  const kw = $("home-q").value.trim();
  const box = $("home-hits");
  if (kw.length < 2) { box.innerHTML = ""; return; }
  homeSearchT = setTimeout(async () => {
    const res = await api(`/api/search?q=${encodeURIComponent(kw)}`);
    if (!res.ok) { box.innerHTML = `<div class="hint">ค้นหาไม่สำเร็จ: ${esc(res.error)}</div>`; return; }
    if (!res.rows.length) {
      box.innerHTML = `<div class="hint">ไม่พบไฟล์ที่ชื่อมีคำว่า “${esc(kw)}”</div>`;
      return;
    }
    box.innerHTML = `
      <div class="dedup-head">พบ ${res.rows.length.toLocaleString()}${res.truncated ? "+" : ""} ไฟล์ — คลิกเพื่อดูในคลังงาน</div>
      <div class="tbl-wrap"><table><tbody>
      ${res.rows.slice(0, 40).map(f => `<tr data-drive="${esc(f.drive)}">
        <td><span class="badge drive">${esc(f.drive)}</span></td>
        <td class="clip" style="max-width:620px" title="${esc(f.relpath)}">${esc(f.relpath)}</td>
        <td class="num">${esc(f.size_human)}</td>
        <td class="num muted">${esc(f.mdate)}</td>
        <td class="num">${goBtn(f.drive, f.relpath, "เปิด", "tiny")}</td></tr>`).join("")}
      </tbody></table></div>
      ${res.rows.length > 40 ? `<div class="home-note">แสดง 40 แถวแรก — ค้นต่อในแท็บ “คลังงาน” เพื่อดูทั้งหมด</div>` : ""}`;
    box.querySelectorAll("tr").forEach(tr => tr.addEventListener("click", () => {
      gotoTab("library");
      $("f-drive").value = tr.dataset.drive;
      $("q").value = kw;
      $("q").dispatchEvent(new Event("input"));
    }));
  }, 350);
});

/* the volume poll can fire loadDrives() while one is already in flight - without
   this the slower response repaints the cards with older mount state */
let drivesSeq = 0;

/* filled from the drive list, which lands seconds before the folder rows do -
   a drive picked in that gap has to stick */
function fillDriveFilter(drives) {
  const sel = $("f-drive"), keep = sel.value;
  sel.innerHTML = `<option value="">ทุกไดรฟ์</option>` + drives.map(d => d.label).sort()
    .map(l => `<option value="${esc(l)}">${esc(l)}</option>`).join("");
  sel.value = drives.some(d => d.label === keep) ? keep : "";
}

function renderSideDrives(drives) {
  const pct = d => d.total_bytes ? d.free_bytes / d.total_bytes * 100 : 101;
  $("side-drives").innerHTML = drives.slice().sort((a, b) => pct(a) - pct(b)).map(d =>
    `<button class="side-drive" data-drive="${esc(d.label)}" title="${esc(d.label)}">` +
    `<svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M2 5 L14 5 L14 11 L2 11 Z M11 8 L12 8"/></svg><span>${esc(d.label)}</span><i class="${pct(d) < 15 ? "bad" : ""}"></i></button>`).join("");
  document.querySelectorAll("#side-drives .side-drive").forEach(b => b.addEventListener("click", () => {
    gotoTab("library"); $("f-drive").value = b.dataset.drive; renderLib();
  }));
}

async function loadDrives() {
  const seq = ++drivesSeq;
  const res = await api("/api/drives");
  if (seq !== drivesSeq) return;
  if (!res.ok) { $("drive-cards").innerHTML = esc(res.error); return; }
  /* seed MOUNTED for the first paint only - after that the 4s volume poll owns
     it (re-seeding here would fight the poll and re-trigger this function) */
  if (!Object.keys(MOUNTED).length) {
    res.drives.forEach(d => { if (d.mount) MOUNTED[d.label] = d.mount; });
  }
  ["rc-drive", "rc-type-drive"].forEach((id, i) => {
    const el = $(id);
    const first = el.options[0].outerHTML;
    el.innerHTML = first + res.drives.map(d =>
      `<option value="${esc(d.label)}">${esc(d.label)}</option>`).join("");
  });
  setSub("home", `${res.drives.length} ไดรฟ์ · ` +
    `${res.drives.reduce((s, d) => s + d.files, 0).toLocaleString()} ไฟล์ · ` +
    human(res.drives.reduce((s, d) => s + d.bytes, 0)));
  renderHomeStats(res.drives);
  const nLow = res.drives.filter(d => d.total_bytes && d.free_bytes / d.total_bytes < 0.15).length;
  setSub("drives", `${res.drives.length} ลูกในคลัง` +
    (nLow ? ` · ${nLow} ลูกใกล้เต็ม` : "") + " — เรียงจากลูกที่ว่างน้อยที่สุด");
  renderSideDrives(res.drives);
  fillDriveFilter(res.drives);
  renderScanRecent(res.drives);
  if (!res.drives.length) {
    $("drive-cards").innerHTML = `<div class="hint">ยังไม่มีไดรฟ์ใน catalog — ไปที่แท็บ "สแกน" เพื่อเริ่ม</div>`;
    return;
  }
  /* fullest first; drives with unknown capacity go last */
  const freePct = d => d.total_bytes ? d.free_bytes / d.total_bytes * 100 : 101;
  $("drive-cards").innerHTML = res.drives.slice().sort((a, b) => freePct(a) - freePct(b)).map(d => {
    const pct = d.total_bytes ? (d.free_bytes / d.total_bytes * 100) : null;
    const usedPct = pct === null ? 0 : 100 - pct;
    const cls = pct === null ? "" : pct < 15 ? "bad" : pct < 30 ? "warn" : "ok";
    const scanned = d.last_scanned ? new Date(d.last_scanned * 1000).toLocaleString("th-TH") : "-";
    return `<div class="card ${cls === "bad" ? "danger" : ""}" data-label="${esc(d.label)}" style="cursor:pointer">
      <div class="card-head">
        <span class="card-ic"><svg width="16" height="16" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M2 5 L14 5 L14 11 L2 11 Z M11 8 L12 8"/></svg></span>
        <div class="card-name"><h3>${esc(d.label)}</h3>
          <div class="scanned">${d.mount ? "เสียบอยู่" : "ไม่ได้เสียบอยู่"}</div></div>
        ${pct === null ? `<div class="free-line muted">ไม่มีข้อมูลพื้นที่</div>` :
          `<div class="free-line ${cls}">ว่าง ${pct.toFixed(0)}% (${esc(d.free_human)})</div>`}
      </div>
      ${pct === null ? "" : `<div class="bar"><div class="fill" style="width:${usedPct.toFixed(1)}%"></div></div>`}
      <div class="stats-line"><span>${d.files.toLocaleString()} ไฟล์ · ${esc(d.bytes_human)}</span>
        <span class="muted">${d.total_bytes ? `ความจุ ${esc(d.total_human)}` : ""}</span></div>
      <div class="scanned">สแกนล่าสุด ${esc(scanned)}</div>
      <div class="card-go">
        ${d.mount ? `${goBtn(d.label, "", "เปิดไดรฟ์")}
             <span class="scanned clip" title="${esc(d.mount)}">${esc(d.mount)}</span>`
          : `<button class="btn-go" data-teach="${esc(d.label)}">บอกที่อยู่ไดรฟ์</button>`}
      </div>
      <button class="card-del" data-label="${esc(d.label)}">ลบออกจาก catalog</button>
    </div>`;
  }).join("");
  /* a drive scanned before mount_path existed (or moved) - let Touch point at it
     once instead of rescanning terabytes */
  document.querySelectorAll("#drive-cards [data-teach]").forEach(btn => {
    btn.addEventListener("click", e => {
      e.stopPropagation();
      const label = btn.dataset.teach;
      const wrap = document.createElement("span");
      wrap.style.cssText = "display:flex;gap:8px;flex:1 1 100%;align-items:center;flex-wrap:wrap";
      wrap.innerHTML = `<input type="text" list="volumes" placeholder="/Volumes/${esc(label)}">
        <button class="btn-go">บันทึก</button>`;
      wrap.addEventListener("click", e2 => e2.stopPropagation());
      btn.replaceWith(wrap);
      const input = wrap.querySelector("input"), save = wrap.querySelector("button");
      input.focus();
      const submit = async () => {
        const path = input.value.trim();
        if (!path) return;
        save.disabled = true;
        const r = await api("/api/drive-path", {method: "POST",
          headers: {"Content-Type": "application/json"},
          body: JSON.stringify({label, path})});
        save.disabled = false;
        if (!r.ok) { goNote(save, r.error, true); return; }
        MOUNTED[label] = r.mount;
        loadDrives();
      };
      save.addEventListener("click", submit);
      input.addEventListener("keydown", ev => { if (ev.key === "Enter") submit(); });
    });
  });
  document.querySelectorAll("#drive-cards .card").forEach(c => c.addEventListener("click", () => {
    gotoTab("library"); $("f-drive").value = c.dataset.label; renderLib();
  }));
  document.querySelectorAll("#drive-cards .card-del").forEach(btn => {
    btn.addEventListener("click", e => {
      e.stopPropagation();
      const label = btn.dataset.label;
      const wrap = document.createElement("div");
      wrap.className = "card-del-confirm";
      wrap.innerHTML = `<span>ลบ "${esc(label)}" ? ไฟล์จริงไม่ถูกแตะ</span>
        <button class="card-del-yes">ลบเลย</button>
        <button class="card-del-no">ยกเลิก</button>`;
      wrap.addEventListener("click", e2 => e2.stopPropagation());
      btn.replaceWith(wrap);
      wrap.querySelector(".card-del-yes").addEventListener("click", async () => {
        const res = await api("/api/forget", {method: "POST",
          headers: {"Content-Type": "application/json"},
          body: JSON.stringify({label})});
        if (!res.ok) {
          wrap.innerHTML = `<span class="card-del-err">${esc(res.error)}</span>`;
          return;
        }
        loadDrives();
        loadFolders();
      });
      wrap.querySelector(".card-del-no").addEventListener("click", () => loadDrives());
    });
  });
}

/* ---------- scan ---------- */
function renderScanRecent(drives) {
  const rows = drives.slice().sort((a, b) => (b.last_scanned || 0) - (a.last_scanned || 0)).slice(0, 6);
  $("scan-recent-panel").hidden = !rows.length;
  $("scan-recent").innerHTML = rows.map(d => `<div class="mini-row">
      <span class="mini-name" title="${esc(d.label)}">${esc(d.label)}</span>
      <span class="mini-meta">${d.files.toLocaleString()} ไฟล์</span>
      <span class="mini-meta">${relTime(d.last_scanned)}</span>
    </div>`).join("");
}

$("scan-btn").addEventListener("click", async () => {
  const path = $("scan-path").value.trim(), label = $("scan-label").value.trim();
  const box = $("scan-progress");
  box.className = "progress-box show";
  if (!path || !label) { box.classList.add("err"); box.textContent = "ต้องใส่ทั้ง path และ label"; return; }
  box.innerHTML = `${CAT_SM}กำลังเริ่ม...`;
  const res = await api("/api/scan", {method: "POST",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({path, label})});
  if (!res.ok) { box.classList.add("err"); box.textContent = res.error; return; }
  $("scan-btn").disabled = true;
  pollJobs();
});

/* ---------- reclaim space ---------- */
let RC_SUMMARY = null, rcMode = "file", rcRows = [], rcOpenRule = null, rcJunkRows = {};

function rcTierBadge(t) {
  return t === "safe" ? '<span class="tier safe">ลบได้</span>'
                      : '<span class="tier review">ดูก่อน</span>';
}

/* one shared clipboard helper: WKWebView allows navigator.clipboard on
   127.0.0.1 (a secure context), execCommand is the fallback for old WebKit */
async function copyLines(lines, btn) {
  const text = lines.join("\n");
  try {
    await navigator.clipboard.writeText(text);
  } catch (e) {
    const ta = document.createElement("textarea");
    ta.value = text; ta.style.position = "fixed"; ta.style.opacity = "0";
    document.body.appendChild(ta); ta.select();
    try { document.execCommand("copy"); } finally { ta.remove(); }
  }
  if (btn) {
    const note = document.createElement("span");
    note.className = "rc-copied";
    note.textContent = `คัดลอก ${lines.length.toLocaleString()} บรรทัดแล้ว`;
    btn.parentNode.querySelectorAll(".rc-copied").forEach(n => n.remove());
    btn.parentNode.appendChild(note);
    setTimeout(() => note.remove(), 2600);
  }
}

/* A path you can actually paste. For a drive that is plugged in right now that
   means the real absolute path; for one sitting on a shelf the drive label is
   the only useful thing we can say. */
function rcPathLines(rows) {
  return rows.map(r => {
    const rel = r.path || r.relpath;
    const mount = MOUNTED[r.drive];
    return mount ? mount.replace(/\/$/, "") + "/" + rel : `[${r.drive}] ${rel}`;
  });
}

function rcRowsTable(rows, withDup) {
  if (!rows.length) return `<div class="hint" style="padding:12px 0">ไม่มีรายการที่ตรงกับเงื่อนไข</div>`;
  return `<div class="tbl-wrap"><table><tbody>
    ${rows.map(r => `<tr>
      <td><span class="badge drive">${esc(r.drive)}</span></td>
      <td class="clip" style="max-width:560px" title="${esc(r.path || r.relpath)}">${esc(r.path || r.relpath)}</td>
      ${withDup ? `<td>${r.copies_elsewhere ? `<span class="rc-badge-dup">มีสำเนาอีก ${r.copies_elsewhere} ไดรฟ์</span>` : ""}</td>` : ""}
      <td class="num muted">${r.files > 1 ? r.files.toLocaleString() + " ไฟล์" : ""}</td>
      <td class="num">${esc(r.size_human)}</td>
      <td class="num muted">${r.mdate ? esc(r.mdate) : "?"}</td>
      <td class="num">${goBtn(r.drive, r.path || r.relpath, "เปิด", "tiny")}</td>
    </tr>`).join("")}
  </tbody></table></div>`;
}

async function loadReclaimSummary() {
  const res = await api("/api/reclaim/summary");
  if (!res.ok) { $("rc-junk").innerHTML = `<div class="hint" style="padding:16px">โหลดไม่สำเร็จ</div>`; return; }
  RC_SUMMARY = res;

  const junkTotal = res.junk.reduce((s, r) => s + r.bytes, 0);
  $("rc-kpi-junk").textContent = human(junkTotal);
  const top = res.bytype.total[0];
  $("rc-kpi-top").textContent = top ? `${top.label} · ${human(top.bytes)}` : "—";

  const shown = res.junk.filter(r => r.files > 0);
  $("rc-junk").innerHTML = shown.length ? shown.map(r => `
    <div class="rc-rule" data-rule="${esc(r.id)}">
      ${rcTierBadge(r.tier)}
      <div class="rc-rule-main">
        <div class="rc-rule-label">${esc(r.label)}</div>
        <div class="rc-rule-note">${esc(r.note)}</div>
      </div>
      <div class="rc-rule-files">${r.files.toLocaleString()} ไฟล์</div>
      <div class="rc-rule-size">${esc(r.bytes_human)}</div>
    </div>
    <div class="rc-detail" id="rc-detail-${esc(r.id)}" hidden></div>`).join("")
    : `<div class="hint" style="padding:16px">ไม่เจอ cache หรือไฟล์ขยะในคลังนี้</div>`;

  document.querySelectorAll("#rc-junk .rc-rule").forEach(row =>
    row.addEventListener("click", () => toggleJunkRule(row.dataset.rule)));

  if (res.bad_mtime && res.bad_mtime.files)
    $("rc-stale").innerHTML = `<br>มี ${res.bad_mtime.files.toLocaleString()} ไฟล์
      (${esc(res.bad_mtime.bytes_human)}) ที่วันที่แก้ไขเชื่อไม่ได้ — ไม่ถูกนับในรายการ “ไม่ได้แตะมานาน”`;

  renderByType();
}

async function toggleJunkRule(id) {
  const box = $("rc-detail-" + id);
  if (!box) return;
  if (!box.hidden) { box.hidden = true; return; }
  box.hidden = false;
  box.innerHTML = `<div class="hint">${CAT_SM} กำลังโหลด…</div>`;
  const res = await api(`/api/reclaim/junk?rule=${encodeURIComponent(id)}&limit=500`);
  if (!res.ok) { box.innerHTML = `<div class="hint">โหลดไม่สำเร็จ</div>`; return; }
  rcJunkRows[id] = res.rows;
  box.innerHTML = rcRowsTable(res.rows, false) + `
    <div class="rc-actions">
      <a class="btn btn-border" href="/api/reclaim/export?kind=junk&rule=${encodeURIComponent(id)}"
         download>ดาวน์โหลด checklist (.md)</a>
      <button class="btn btn-border" data-copy-rule="${esc(id)}">คัดลอก path ทั้งก้อน</button>
    </div>`;
  box.querySelector("[data-copy-rule]").addEventListener("click", e =>
    copyLines(rcPathLines(rcJunkRows[id] || []), e.target));
}

async function loadBigOld() {
  const box = $("rc-big");
  box.innerHTML = `<div class="hint">${CAT_SM} กำลังคำนวณ…</div>`;
  const gb = $("rc-gb").value, years = $("rc-years").value, drive = $("rc-drive").value;
  const res = await api(`/api/reclaim/bigold?gb=${gb}&years=${years}&mode=${rcMode}` +
                        `&drive=${encodeURIComponent(drive)}&limit=200`);
  if (!res.ok) { box.innerHTML = `<div class="hint">โหลดไม่สำเร็จ</div>`; return; }
  rcRows = res.rows;
  /* headline = every match, not just the rows on screen */
  const total = res.total || {items: rcRows.length,
                              bytes: rcRows.reduce((s, r) => s + r.size, 0)};
  $("rc-kpi-big").textContent = human(total.bytes);
  const capped = total.items > rcRows.length
    ? ` (แสดง ${rcRows.length.toLocaleString()} อันดับแรก)` : "";
  const qs = `kind=bigold&gb=${gb}&years=${years}&mode=${rcMode}&drive=${encodeURIComponent(drive)}&limit=1000`;
  box.innerHTML = `
    <div class="dedup-head">${total.items.toLocaleString()} รายการ${capped} ·
      คืนพื้นที่ได้ <span class="save">~${human(total.bytes)}</span></div>
    ${rcRowsTable(rcRows, rcMode === "file")}
    <div class="rc-actions">
      <a class="btn btn-border" href="/api/reclaim/export?${qs}" download>ดาวน์โหลด checklist (.md)</a>
      <button class="btn btn-border" id="rc-copy-big">คัดลอก path ทั้งก้อน</button>
    </div>`;
  $("rc-copy-big").addEventListener("click", e => copyLines(rcPathLines(rcRows), e.target));
}

function renderByType() {
  if (!RC_SUMMARY) return;
  const drive = $("rc-type-drive").value;
  const rows = drive ? (RC_SUMMARY.bytype.drives[drive] || []) : RC_SUMMARY.bytype.total;
  const max = rows.length ? rows[0].bytes : 1;
  $("rc-bytype").innerHTML = rows.length ? rows.map(r => `
    <div class="rc-bar">
      <span class="rc-bar-name">${esc(r.label)}</span>
      <span class="rc-bar-track"><i style="width:${(r.bytes / max * 100).toFixed(1)}%"></i></span>
      <span class="rc-bar-val">${esc(r.bytes_human)} · ${r.files.toLocaleString()} ไฟล์</span>
    </div>`).join("") : `<div class="hint" style="padding:12px 0">ไม่มีข้อมูล</div>`;
}

document.querySelectorAll(".rc-tabs button").forEach(b => b.addEventListener("click", () => {
  document.querySelectorAll(".rc-tabs button").forEach(x => x.classList.toggle("on", x === b));
  document.querySelectorAll("#view-reclaim .rc-sec").forEach(sec =>
    sec.hidden = sec.dataset.pane !== b.dataset.pane);
}));
$("rc-mode-file").addEventListener("click", () => {
  rcMode = "file";
  $("rc-mode-file").classList.add("on"); $("rc-mode-folder").classList.remove("on");
  loadBigOld();
});
$("rc-mode-folder").addEventListener("click", () => {
  rcMode = "folder";
  $("rc-mode-folder").classList.add("on"); $("rc-mode-file").classList.remove("on");
  loadBigOld();
});
["rc-gb", "rc-years", "rc-drive"].forEach(id =>
  $(id).addEventListener("change", loadBigOld));
$("rc-type-drive").addEventListener("change", renderByType);

/* first visit to the tab does the work - not on every page load */
let reclaimLoaded = false;
function ensureReclaimLoaded() {
  if (reclaimLoaded) return;
  reclaimLoaded = true;
  loadReclaimSummary();
  loadBigOld();
  loadMovePlan();
}

/* --- แผนย้ายของ (Phase 3) --- */
async function loadMovePlan() {
  const box = $("rc-moveplan");
  const target = $("rc-target").value;
  $("rc-plan-dl").href = `/api/reclaim/export?kind=moveplan&target=${target}`;
  box.innerHTML = `<div class="hint">${CAT_SM} กำลังวางแผน…</div>`;
  const res = await api(`/api/reclaim/moveplan?target=${target}`);
  if (!res.ok) { box.innerHTML = `<div class="hint">โหลดไม่สำเร็จ</div>`; return; }
  if (!res.plans.length) {
    box.innerHTML = `<div class="rc-card"><div class="home-note" style="padding:16px">
      ทุกไดรฟ์เหลือที่ว่างเกิน ${res.target_pct}% แล้ว ไม่ต้องย้ายอะไร 🎉</div></div>`;
    return;
  }
  const dest = res.destinations.map(d =>
    `<span>ปลายทาง <b>${esc(d.name)}</b> · ว่าง ${esc(d.free_human)} (รับเพิ่มได้ ${esc(d.left_human)})</span>`).join("");
  box.innerHTML = `
    <div class="dedup-head">ย้ายรวม <span class="save">${esc(res.total_moved_human)}</span>${
      res.total_short ? ` · ยังไม่มีที่ไป ${esc(res.total_short_human)}` : ""}</div>
    <div class="rc-dest">${dest || '<span>ไม่มีไดรฟ์ไหนว่างพอจะรับของ</span>'}</div>
    <div class="rc-card">
      ${res.plans.map(p => `
        <div class="rc-plan">
          <div class="rc-plan-head">
            <span class="rc-plan-drive">${esc(p.drive)}</span>
            <span class="rc-plan-pct">ว่าง ${p.pct_before}% → <b>${p.pct_after}%</b>
              · ต้องเคลียร์ ${esc(p.need_human)}${
              p.scanned_days != null ? ` · สแกนเมื่อ ${p.scanned_days} วันก่อน` : ""}</span>
          </div>
          ${p.moves.map(m => `
            <div class="rc-move">
              <span class="rc-move-folder" title="${esc(m.folder)}">${esc(m.folder)}</span>
              <span class="rc-move-when">ไฟล์ใหม่สุด ${m.mdate ? esc(m.mdate) : "?"}</span>
              <span class="rc-move-size">${esc(m.size_human)}</span>
              <span class="rc-move-to">→ ${esc(m.to)}</span>
            </div>`).join("")}
          ${p.short ? `<div class="rc-short">ยังขาดอีก ${esc(p.short_human)} — ${esc(p.reason)}</div>` : ""}
        </div>`).join("")}
    </div>`;
}
$("rc-target").addEventListener("change", loadMovePlan);

/* --- งานเดียวกันอยู่หลายไดรฟ์ (ยิงเมื่อกด เพราะต้องเทียบไฟล์ทีละก้อน ~5-7 วิ) --- */
$("rc-consol-btn").addEventListener("click", async () => {
  const box = $("rc-consol"), btn = $("rc-consol-btn");
  btn.disabled = true;
  box.innerHTML = `<div class="hint" style="margin-top:12px">${CAT_SM} กำลังเทียบไฟล์ในแต่ละโฟลเดอร์…</div>`;
  const res = await api("/api/reclaim/consolidate");
  btn.disabled = false;
  if (!res.ok) { box.innerHTML = `<div class="hint">โหลดไม่สำเร็จ</div>`; return; }
  if (!res.rows.length) {
    box.innerHTML = `<div class="home-note">ไม่เจองานที่ชื่อซ้ำกันข้ามไดรฟ์แบบมีนัยสำคัญ</div>`;
    return;
  }
  const dup = res.rows.filter(r => r.verdict === "copy");
  const gain = dup.reduce((s, r) => s + r.overlap, 0);
  const label = {copy: "สำเนาซ้ำ", partial: "ซ้ำบางส่วน", split: "งานถูกแบ่ง"};
  box.innerHTML = `
    <div class="dedup-head" style="margin-top:14px">${res.rows.length} งาน${
      dup.length ? ` · เป็นสำเนาซ้ำ ${dup.length} งาน คืนได้ <span class="save">~${human(gain)}</span>` : ""}</div>
    <div class="rc-card">
      ${res.rows.map(r => `
        <div class="rc-plan">
          <div class="rc-plan-head">
            <span class="rc-verdict ${esc(r.verdict)}">${label[r.verdict] || ""}</span>
            <span class="rc-plan-drive">${esc(r.folder)}</span>
            <span class="rc-plan-pct">${esc(r.total_human)} · ซ้อนทับ ${r.overlap_pct}%</span>
          </div>
          <div class="rc-sides">${r.sides.slice(0, 3).map(s =>
            `<span class="badge drive">${esc(s.drive)}</span> ${s.files.toLocaleString()} ไฟล์ ${esc(s.size_human)}`
            ).join(" &nbsp;·&nbsp; ")}</div>
          <div class="rc-sides">${esc(r.advice)}</div>
        </div>`).join("")}
    </div>`;
});

/* ---------- dedup ---------- */

$("dedup-btn").addEventListener("click", async () => {
  const box = $("dedup-progress");
  box.className = "progress-box show";
  box.innerHTML = `${CAT_SM}กำลังหาไฟล์ซ้ำ (ครั้งแรกอาจใช้เวลาสักครู่ - กำลังสร้าง index)...`;
  $("dedup-results").innerHTML = "";
  const res = await api("/api/dedup", {method: "POST",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({min_size: Number($("dedup-min").value)})});
  if (!res.ok) { box.classList.add("err"); box.textContent = res.error; return; }
  $("dedup-btn").disabled = true;
  pollJobs();
});

function renderDedup(j) {
  const box = $("dedup-progress");
  if (j.status === "done") {
    box.className = "progress-box";
    if (!j.groups.length) {
      $("dedup-results").innerHTML = `<div class="dedup-head">ไม่เจอไฟล์ซ้ำที่ขนาด ≥ ${human(j.min_size)}</div>`;
      return;
    }
    $("dedup-results").innerHTML = `
      <div class="dedup-head">เจอ ${j.group_count.toLocaleString()} กลุ่มไฟล์ซ้ำ ·
        คืนพื้นที่ได้ <span class="save">~${esc(j.total_waste_human)}</span>
        ${j.group_count > j.groups.length ? `(แสดง ${j.groups.length} กลุ่มแรก เรียงตามพื้นที่ที่คืนได้)` : ""}</div>
      ${j.groups.map(g => `<details class="dgroup"><summary>
          <span class="fname">${esc(g.filename)}</span>
          <span class="meta">${esc(g.size_human)} × ${g.copies} ชุด</span>
          <span class="waste">คืนได้ ${esc(g.waste_human)}</span></summary>
        <ul>${g.members.map(m => `<li><span class="badge drive">${esc(m.drive)}</span> ${esc(m.relpath)} <span class="muted">(${esc(m.mdate)})</span></li>`).join("")}</ul>
      </details>`).join("")}
      <div class="readonly-note">จับคู่จาก <b>ชื่อไฟล์ + ขนาดเท่ากันเป๊ะ</b> — ไม่ได้เปิดอ่านเนื้อไฟล์
        (ไม่ต้องเสียบไดรฟ์ถึงดูได้) ไฟล์คนละใบที่บังเอิญชื่อและขนาดตรงกันจึงติดมาได้
        เช็กก่อนลบทุกครั้ง<br>
        โหมดอ่านอย่างเดียว — เว็บนี้ไม่ลบ/ย้ายไฟล์ ใช้รายการนี้ไปตัดสินใจเองบนเครื่อง</div>`;
  } else if (j.status === "error") {
    box.className = "progress-box show err";
    box.textContent = "ผิดพลาด: " + j.error;
  }
}

/* ---------- job polling ---------- */
let pollT = null;
async function pollJobs() {
  clearTimeout(pollT);
  const res = await api("/api/jobs");
  if (!res.ok) return;
  const s = res.jobs.scan, d = res.jobs.dedup;
  const sbox = $("scan-progress");
  if (s.status === "running") {
    sbox.className = "progress-box show";
    sbox.innerHTML = `${CAT_LG}กำลังสแกน <b>${esc(s.label)}</b> ...
      <div class="big">${(s.count || 0).toLocaleString()} ไฟล์</div>`;
    $("scan-btn").disabled = true;
  } else if (s.status === "done" && $("scan-btn").disabled) {
    sbox.className = "progress-box show";
    sbox.innerHTML = `เสร็จแล้ว: <b>${esc(s.label)}</b> —
      <div class="big">${s.files.toLocaleString()} ไฟล์ · ${esc(s.bytes_human)}</div>
      ใช้เวลา ${Math.round(s.seconds)} วินาที
      ${s.disk_total ? `· พื้นที่ว่าง ${esc(s.disk_free_human)} / ${esc(s.disk_total_human)} (${s.pct_free}%)` : ""}
      ${s.unreadable ? `<div class="card-del-err">อ่านไม่ได้ ${s.unreadable.toLocaleString()} รายการ — catalog ของไดรฟ์นี้ไม่ครบ</div>` : ""}`;
    $("scan-btn").disabled = false;
    loadDrives(); loadFolders();
  } else if (s.status === "error" && $("scan-btn").disabled) {
    sbox.className = "progress-box show err";
    sbox.textContent = "สแกนไม่สำเร็จ: " + s.error;
    $("scan-btn").disabled = false;
  }
  if (d.status === "running") {
    $("dedup-btn").disabled = true;
  } else if ($("dedup-btn").disabled && (d.status === "done" || d.status === "error")) {
    $("dedup-btn").disabled = false;
    renderDedup(d);
  } else if (d.status === "done" && $("dedup-results").innerHTML === "") {
    renderDedup(d);
  }
  if (s.status === "running" || d.status === "running") pollT = setTimeout(pollJobs, 1000);
}

/* ---------- drive plug-in watcher ---------- */
let scanVolsKey = null;
function renderScanVolumes(vols) {
  const key = JSON.stringify(vols);
  if (key === scanVolsKey || !vols.length && scanVolsKey === null) return;
  scanVolsKey = key;
  $("scan-vols").innerHTML = vols.length ? vols.map((x, i) =>
    `<button class="vol" data-i="${i}">${esc(x.name)}</button>`).join("")
    : `<span class="hint">ยังไม่พบไดรฟ์ — เสียบ HDD แล้วรอสักครู่</span>`;
  document.querySelectorAll("#scan-vols .vol").forEach(b => b.addEventListener("click", () => {
    const x = vols[b.dataset.i];
    $("scan-path").value = x.path;
    $("scan-label").value = x.known_label || x.name;
  }));
}
let knownVols = null;   // Map(path -> volume obj); null = no baseline yet
async function pollVolumes() {
  try {
    const v = await api("/api/volumes");
    if (v.ok) {
      const before = Object.keys(MOUNTED).sort().join("|");
      MOUNTED = v.mounted || {};
      if (Object.keys(MOUNTED).sort().join("|") !== before) {
        refreshGoButtons();
        renderConnected();
        /* a card shows either the drive's path or a "บอกที่อยู่ไดรฟ์" prompt -
           greying the button isn't enough, the card body has to be rebuilt */
        loadDrives();
      }
      const cur = new Map(v.volumes.map(x => [x.path, x]));
      $("volumes").innerHTML = v.volumes.map(x => `<option value="${esc(x.path)}">`).join("");
      renderScanVolumes(v.volumes);
      if (knownVols !== null) {
        for (const [p, x] of cur) if (!knownVols.has(p)) showDriveToast(x);
        for (const p of knownVols.keys()) if (!cur.has(p)) removeDriveToast(p);
      }
      knownVols = cur;
    }
  } catch (e) { /* server briefly unreachable - keep polling */ }
  setTimeout(pollVolumes, 4000);
}

function showDriveToast(x) {
  if (document.querySelector(`.toast[data-path="${CSS.escape(x.path)}"]`)) return;
  const label = x.known_label || x.name;
  const sub = x.last_scanned
    ? `เคยสแกนเป็น "${x.known_label}" ล่าสุด ${new Date(x.last_scanned * 1000).toLocaleDateString("th-TH")}`
    : "ยังไม่เคยสแกนเข้า catalog";
  const el = document.createElement("div");
  el.className = "toast";
  el.dataset.path = x.path;
  el.innerHTML = `<div class="t-title">💾 เสียบไดรฟ์: ${esc(x.name)}</div>
    <div class="t-sub">${esc(sub)}</div>
    <div class="t-actions">
      <button class="btn t-scan">สแกนเลย</button>
      <button class="btn btn-border t-close">ปิด</button>
    </div>`;
  el.querySelector(".t-scan").addEventListener("click", async () => {
    gotoTab("scan");
    $("scan-path").value = x.path;
    $("scan-label").value = label;
    el.remove();
    const box = $("scan-progress");
    box.className = "progress-box show";
    box.innerHTML = `${CAT_SM}กำลังเริ่ม...`;
    const res = await api("/api/scan", {method: "POST",
      headers: {"Content-Type": "application/json"},
      body: JSON.stringify({path: x.path, label})});
    if (!res.ok) { box.classList.add("err"); box.textContent = res.error; return; }
    $("scan-btn").disabled = true;
    pollJobs();
  });
  el.querySelector(".t-close").addEventListener("click", () => el.remove());
  $("drive-toasts").appendChild(el);
}

function removeDriveToast(p) {
  const el = document.querySelector(`.toast[data-path="${CSS.escape(p)}"]`);
  if (el) el.remove();
}

/* ---------- update check + self-update ---------- */
async function checkUpdate() {
  try {
    const res = await api("/api/update");
    if (!res.ok) return;
    $("set-update").checked = !!res.enabled;
    if (res.available && res.enabled && sessionStorage.getItem("hddcat-update-dismissed") !== "1") {
      $("update-banner").hidden = false;
      $("ub-text").innerHTML = `🐈 มีเวอร์ชันใหม่ v${esc(res.latest)} — ${esc(res.notes || "")}`;
    }
  } catch (e) { /* offline - fail silently, try again next launch */ }
}

$("ub-dismiss").addEventListener("click", () => {
  $("update-banner").hidden = true;
  sessionStorage.setItem("hddcat-update-dismissed", "1");
});

$("ub-skip").addEventListener("click", async (e) => {
  e.preventDefault();
  await api("/api/update", {method: "POST", headers: {"Content-Type": "application/json"},
    body: JSON.stringify({action: "disable"})});
  $("update-banner").hidden = true;
  $("set-update").checked = false;
});

$("ub-apply").addEventListener("click", async () => {
  $("ub-apply").disabled = true;
  $("ub-text").innerHTML = `${CAT_SM}กำลังดาวน์โหลดและติดตั้งอัปเดต...`;
  const res = await api("/api/update", {method: "POST", headers: {"Content-Type": "application/json"},
    body: JSON.stringify({action: "apply"})});
  if (!res.ok) {
    $("ub-text").textContent = "ผิดพลาด: " + res.error;
    $("ub-apply").disabled = false;
    return;
  }
  pollUpdateJob();
});

let updatePollT = null;
async function pollUpdateJob() {
  clearTimeout(updatePollT);
  const res = await api("/api/jobs");
  if (!res.ok) return;
  const u = res.jobs.update || {};
  if (u.status === "running") {
    updatePollT = setTimeout(pollUpdateJob, 1500);
  } else if (u.status === "done") {
    $("update-banner").hidden = false;
    $("ub-text").innerHTML =
      `✅ อัปเดตเป็น v${esc(u.version)} แล้ว — ปิดแอป (คลิกขวาไอคอนแมวใน Dock &gt; Quit) แล้วเปิดใหม่`;
    $("ub-actions").style.display = "none";
  } else if (u.status === "error") {
    $("ub-text").textContent = "อัปเดตไม่สำเร็จ: " + u.error;
    $("ub-apply").disabled = false;
  }
}

/* ---------- version chip (manual check) ---------- */
const VC_LABEL = `v${HDDCAT_VERSION}`;
function vcReset() {
  const chip = $("version-chip");
  chip.classList.remove("vc-available");
  chip.innerHTML = VC_LABEL;
}
$("version-chip").addEventListener("click", async () => {
  const chip = $("version-chip");
  if (chip.disabled) return;
  chip.disabled = true;
  chip.classList.remove("vc-available");
  chip.innerHTML = `${CAT_SM}กำลังเช็ค...`;
  try {
    const res = await api("/api/update?force=1");
    if (!res.ok) throw new Error("check failed");
    if (res.available) {
      chip.classList.add("vc-available");
      chip.innerHTML = `มีเวอร์ชันใหม่ v${esc(res.latest)} ↑`;
      $("update-banner").hidden = false;
      $("ub-text").innerHTML = `🐈 มีเวอร์ชันใหม่ v${esc(res.latest)} — ${esc(res.notes || "")}`;
      sessionStorage.removeItem("hddcat-update-dismissed");
    } else {
      chip.innerHTML = `✓ ล่าสุดแล้ว (v${esc(res.current)})`;
      setTimeout(vcReset, 2500);
    }
  } catch (e) {
    chip.innerHTML = "เช็คไม่ได้ (ออฟไลน์?)";
    setTimeout(vcReset, 2500);
  } finally {
    chip.disabled = false;
  }
});

/* ---------- settings ---------- */
$("set-update").addEventListener("change", async e => {
  const res = await api("/api/update", {method: "POST", headers: {"Content-Type": "application/json"},
    body: JSON.stringify({action: e.target.checked ? "enable" : "disable"})});
  if (!res.ok) e.target.checked = !e.target.checked;
});
$("set-check").addEventListener("click", () => $("version-chip").click());

/* ---------- init ---------- */
(async () => {
  loadDrives();
  loadFolders();
  loadMcpPanel();
  pollJobs();
  pollVolumes();
  checkUpdate();
  const h = location.hash.slice(1);
  if (h && document.querySelector('.tab-btn[data-tab="' + h + '"]')) gotoTab(h);
  if (location.hash === "#demo-toast") {
    gotoTab("scan");
    /* demo hook: deterministic toast for docs/screenshots */
    showDriveToast({ path: "/Volumes/WD-4TB-01", name: "WD-4TB-01", known_label: "WD-4TB-01", last_scanned: 1784130000 });
  }
})();
</script>
</body>
</html>
"""


def cmd_serve(args):
    from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
    from urllib.parse import urlparse, parse_qs

    db_path = args.db
    assets_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "assets")
    dist_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "dist")

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, fmt, *a):
            pass  # keep the terminal quiet

        def _send(self, code, body, ctype, no_store=False):
            data = body.encode("utf-8") if isinstance(body, str) else body
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            if no_store:
                self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def _json(self, obj, code=200):
            # API answers change under the UI's feet (a scan finishes, a drive is
            # unplugged) - without this the browser heuristically caches them and
            # shows a drive as reachable after it's gone
            self._send(code, json.dumps(obj, ensure_ascii=False),
                       "application/json; charset=utf-8", no_store=True)

        def _from_our_page(self, writing=False):
            """Refuse anything that did not come from the UI we serve.

            Binding to 127.0.0.1 keeps other machines out, but not a web page
            the user already has open. DNS rebinding points evil.com at
            127.0.0.1, after which the browser treats this server as the page's
            own origin and can read /api/search - every filename and client name
            on every cataloged drive. And a plain <form> POST is exempt from
            preflight, so a page could fire /api/forget or /api/scan without
            ever being allowed to read the reply.

            Both need a Host header naming someone else, or a body no <form>
            can send. The real UI always passes: it is loaded from loopback and
            posts application/json.
            """
            port = self.server.server_address[1]
            allowed = {"127.0.0.1:%d" % port, "localhost:%d" % port}
            if (self.headers.get("Host") or "").strip().lower() not in allowed:
                self._json({"ok": False, "error": "ปฏิเสธ: Host ไม่ใช่เครื่องนี้"}, 403)
                return False
            origin = self.headers.get("Origin")
            if origin and urlparse(origin).netloc.lower() not in allowed:
                self._json({"ok": False, "error": "ปฏิเสธ: ข้ามโดเมน"}, 403)
                return False
            if writing:
                ctype = (self.headers.get("Content-Type") or "").split(";")[0]
                if ctype.strip().lower() != "application/json":
                    self._json({"ok": False, "error": "ต้องเป็น application/json"}, 415)
                    return False
            return True

        def do_GET(self):
            try:
                if not self._from_our_page():
                    return
                u = urlparse(self.path)
                q = parse_qs(u.query)
                route = u.path
                if route == "/":
                    html = INDEX_HTML.replace("{{VERSION}}", __version__)
                    shown_db = os.path.abspath(db_path).replace(os.path.expanduser("~"), "~", 1)
                    html = html.replace("{{DB}}", shown_db.replace("&", "&amp;").replace("<", "&lt;"))
                    # same URL every release - a cached page means an updated
                    # HDDCAT keeps serving the previous version's UI
                    self._send(200, html, "text/html; charset=utf-8", no_store=True)
                elif route == "/hero.jpg":
                    self._send(200, base64.b64decode(HERO_JPG_B64), "image/jpeg")
                elif route == "/theme.css":
                    # optional override file next to catalog.py (Touch's custom CSS)
                    theme = os.path.join(os.path.dirname(os.path.abspath(__file__)), "theme.css")
                    css = "/* no theme.css - using built-in tokens */"
                    if os.path.exists(theme):
                        with open(theme, encoding="utf-8") as f:
                            css = f.read()
                    self._send(200, css, "text/css; charset=utf-8", no_store=True)
                elif route == "/api/folders":
                    conn = get_conn(db_path)
                    out = sort_folders(list(smart_folders_cached(conn)),
                                       q.get("sort", ["client"])[0])
                    conn.close()
                    self._json({"ok": True, "rows": out})
                elif route == "/api/drives":
                    conn = get_conn(db_path)
                    drives = drives_overview(conn)
                    for d in drives:
                        d["mount"] = resolve_drive_mount(conn, d["label"])
                    conn.close()
                    for d in drives:
                        d["bytes_human"] = human_size(d["bytes"])
                        d["total_human"] = human_size(d["total_bytes"]) if d["total_bytes"] else None
                        d["free_human"] = human_size(d["free_bytes"]) if d["free_bytes"] is not None else None
                    self._json({"ok": True, "drives": drives})
                elif route == "/api/search":
                    kw = q.get("q", [""])[0].strip()
                    if len(kw) < 2:
                        self._json({"ok": True, "rows": [], "truncated": False})
                        return
                    conn = get_conn(db_path)
                    rows = search_files(conn, kw, limit=501)
                    truncated = len(rows) > 500
                    # results are ordered by drive then path, so a cut at 500 is
                    # a cut through the alphabet: everything on the last drives
                    # simply never appears. We cannot rank by relevance here, but
                    # we can stop pretending 500 was the whole answer.
                    total = count_search_files(conn, kw) if truncated else len(rows)
                    conn.close()
                    self._json({"ok": True, "truncated": truncated, "total": total, "rows": [
                        {"drive": r[0], "relpath": r[1], "size": r[2],
                         "size_human": human_size(r[2]),
                         "mdate": time.strftime("%Y-%m-%d", time.localtime(r[3]))}
                        for r in rows[:500]]})
                elif route == "/api/reclaim/summary":
                    conn = get_conn(db_path)
                    payload = {"ok": True,
                               "junk": reclaim_junk_summary(conn),
                               "bytype": reclaim_by_type(conn),
                               "bad_mtime": reclaim_bad_mtime(conn)}
                    conn.close()
                    self._json(payload)
                elif route == "/api/reclaim/junk":
                    conn = get_conn(db_path)
                    rows = reclaim_junk_files(conn, q.get("rule", [""])[0],
                                              limit=int(q.get("limit", ["500"])[0]))
                    conn.close()
                    if rows is None:
                        self._json({"ok": False, "error": "ไม่รู้จักกฎนี้"}, 400)
                    else:
                        self._json({"ok": True, "rows": rows})
                elif route == "/api/reclaim/bigold":
                    conn = get_conn(db_path)
                    min_bytes = int(float(q.get("gb", ["1"])[0]) * 1024 ** 3)
                    years = float(q.get("years", ["3"])[0])
                    drive = q.get("drive", [""])[0] or None
                    mode = q.get("mode", ["file"])[0]
                    rows = reclaim_mark_duplicates(conn, reclaim_bigold(
                        conn, min_bytes, years, drive=drive, mode=mode,
                        limit=int(q.get("limit", ["200"])[0])))
                    total = reclaim_bigold_total(conn, min_bytes, years, drive=drive, mode=mode)
                    conn.close()
                    self._json({"ok": True, "rows": rows, "total": total})
                elif route == "/api/reclaim/moveplan":
                    conn = get_conn(db_path)
                    payload = reclaim_move_plan(
                        conn, target_free=float(q.get("target", ["15"])[0]) / 100.0)
                    conn.close()
                    payload["ok"] = True
                    self._json(payload)
                elif route == "/api/reclaim/consolidate":
                    conn = get_conn(db_path)
                    rows = reclaim_consolidate(conn)
                    conn.close()
                    self._json({"ok": True, "rows": rows})
                elif route == "/api/reclaim/export":
                    conn = get_conn(db_path)
                    if q.get("kind", ["bigold"])[0] == "moveplan":
                        plan = reclaim_move_plan(
                            conn, target_free=float(q.get("target", ["15"])[0]) / 100.0)
                        conn.close()
                        data = reclaim_move_markdown(plan).encode("utf-8")
                        self.send_response(200)
                        self.send_header("Content-Type", "text/markdown; charset=utf-8")
                        self.send_header("Content-Disposition",
                                         'attachment; filename="hddcat-move-plan.md"')
                        self.send_header("Content-Length", str(len(data)))
                        self.end_headers()
                        self.wfile.write(data)
                        return
                    if q.get("kind", ["bigold"])[0] == "junk":
                        rule_id = q.get("rule", [""])[0]
                        rule = _RULES_BY_ID.get(rule_id)
                        rows = reclaim_junk_files(conn, rule_id, limit=5000) or []
                        title = "ของที่ลบได้ — " + (rule["label"] if rule else "junk")
                        note = rule["note"] if rule else ""
                    else:
                        rows = reclaim_mark_duplicates(conn, reclaim_bigold(
                            conn,
                            int(float(q.get("gb", ["1"])[0]) * 1024 ** 3),
                            float(q.get("years", ["3"])[0]),
                            drive=q.get("drive", [""])[0] or None,
                            mode=q.get("mode", ["file"])[0],
                            limit=int(q.get("limit", ["1000"])[0])))
                        title = "ใหญ่และไม่ได้แตะมานาน"
                        note = ("ตรวจก่อนลบทุกครั้ง - รายการนี้ดูจากข้อมูลใน catalog "
                                "ไม่ได้เปิดอ่านไฟล์จริง")
                    conn.close()
                    data = reclaim_markdown(title, rows, note).encode("utf-8")
                    self.send_response(200)
                    self.send_header("Content-Type", "text/markdown; charset=utf-8")
                    self.send_header("Content-Disposition",
                                     'attachment; filename="hddcat-reclaim.md"')
                    self.send_header("Content-Length", str(len(data)))
                    self.end_headers()
                    self.wfile.write(data)
                elif route == "/api/files":
                    drive = q.get("drive", [""])[0]
                    folder = q.get("folder", [""])[0]
                    conn = get_conn(db_path)
                    rows = files_in_folder(conn, drive, folder, limit=1000)
                    conn.close()
                    self._json({"ok": True, "rows": rows, "truncated": len(rows) >= 1000})
                elif route == "/api/jobs":
                    self._json({"ok": True, "jobs": _jobs_snapshot()})
                elif route == "/api/update":
                    force = q.get("force", ["0"])[0] in ("1", "true", "yes")
                    st = check_update(force=force)
                    latest = st.get("latest")
                    available = bool(latest) and _is_newer(latest, __version__)
                    self._json({"ok": True, "current": __version__, "latest": latest,
                                "url": st.get("url"), "notes": st.get("notes") or "",
                                "available": available, "enabled": st.get("enabled", True)})
                elif route == "/api/mcp-setup":
                    self._json(dict(mcp_setup_info(db_path), ok=True))
                elif route == "/api/volumes":
                    vols = []
                    mounted = {}
                    try:
                        conn = get_conn(db_path)
                        known = {r[0]: r[1] for r in conn.execute(
                            "SELECT drive_label, last_scanned FROM drives")}
                        # which cataloged drives can we reach right now? drives the
                        # UI can "go to folder" on (cheap: unplugged ones fail isdir)
                        for lbl in sorted(known):
                            m = resolve_drive_mount(conn, lbl)
                            if m:
                                mounted[lbl] = m
                        conn.close()
                        # a drive is "known" because we can reach it at this mount
                        # point -- not because its volume name happens to equal the
                        # label the user typed. Matching on the name alone made any
                        # drive labelled after its sticker look brand new on every
                        # plug-in, and the toast then offered to scan it a second
                        # time under a second label.
                        by_path = {}
                        for lbl, m in mounted.items():
                            by_path.setdefault(os.path.normpath(m), lbl)
                        for v in sorted(os.listdir("/Volumes")):
                            if v.startswith("."):
                                continue
                            full = os.path.join("/Volumes", v)
                            if os.path.islink(full):
                                continue  # e.g. "Macintosh HD" firmlink to /
                            lbl = v if v in known else by_path.get(os.path.normpath(full))
                            vols.append({"path": full, "name": v,
                                         "known_label": lbl,
                                         "last_scanned": known.get(lbl)})
                    except OSError:
                        pass
                    self._json({"ok": True, "volumes": vols, "mounted": mounted})
                elif route.startswith("/assets/"):
                    name = os.path.basename(route[len("/assets/"):])
                    ctypes = {".jpg": "image/jpeg", ".jpeg": "image/jpeg",
                              ".png": "image/png", ".webp": "image/webp",
                              ".svg": "image/svg+xml"}
                    ext = os.path.splitext(name)[1].lower()
                    fpath = os.path.join(assets_dir, name)
                    if ext in ctypes and os.path.isfile(fpath):
                        with open(fpath, "rb") as f:
                            self._send(200, f.read(), ctypes[ext])
                    else:
                        self._json({"ok": False, "error": "not found"}, 404)
                elif route == "/download/HDDCAT.zip":
                    zpath = os.path.join(dist_dir, "HDDCAT.zip")
                    if os.path.isfile(zpath):
                        with open(zpath, "rb") as f:
                            data = f.read()
                        self.send_response(200)
                        self.send_header("Content-Type", "application/zip")
                        self.send_header("Content-Disposition",
                                          'attachment; filename="HDDCAT.zip"')
                        self.send_header("Content-Length", str(len(data)))
                        self.end_headers()
                        self.wfile.write(data)
                    else:
                        self._json({"ok": False, "error": "not found"}, 404)
                else:
                    self._json({"ok": False, "error": "not found"}, 404)
            except (BrokenPipeError, ConnectionResetError):
                pass
            except Exception as e:
                try:
                    self._json({"ok": False, "error": str(e)}, 500)
                except OSError:
                    pass

        def do_POST(self):
            try:
                if not self._from_our_page(writing=True):
                    return
                length = int(self.headers.get("Content-Length") or 0)
                body = json.loads(self.rfile.read(length) or b"{}")
                if self.path == "/api/scan":
                    path = (body.get("path") or "").strip()
                    label = (body.get("label") or "").strip()
                    if not path or not label:
                        self._json({"ok": False, "error": "ต้องใส่ทั้ง path และ label"}, 400)
                        return
                    if not os.path.isdir(path):
                        self._json({"ok": False, "error": f"ไม่พบ path {path}"}, 400)
                        return
                    ok, err = _start_scan_job(db_path, path, label)
                    self._json({"ok": ok, "error": err}, 200 if ok else 409)
                elif self.path == "/api/dedup":
                    try:
                        min_size = max(0, int(body.get("min_size") or 1048576))
                    except (TypeError, ValueError):
                        min_size = 1048576
                    ok, err = _start_dedup_job(db_path, min_size)
                    self._json({"ok": ok, "error": err}, 200 if ok else 409)
                elif self.path == "/api/update":
                    action = (body.get("action") or "").strip()
                    if action == "disable":
                        s = _load_update_settings()
                        s["enabled"] = False
                        _save_update_settings(s)
                        self._json({"ok": True, "enabled": False})
                    elif action == "enable":
                        s = _load_update_settings()
                        s["enabled"] = True
                        _save_update_settings(s)
                        self._json({"ok": True, "enabled": True})
                    elif action == "apply":
                        ok, err = _start_update_job()
                        self._json({"ok": ok, "error": err}, 200 if ok else 409)
                    else:
                        self._json({"ok": False, "error": "unknown action"}, 400)
                elif self.path == "/api/forget":
                    label = (body.get("label") or "").strip()
                    if not label:
                        self._json({"ok": False, "error": "ต้องระบุ label"}, 400)
                        return
                    with _JOBS_LOCK:
                        scanning = _JOBS["scan"].get("status") == "running"
                    if scanning:
                        self._json({"ok": False, "error": "รอ scan เสร็จก่อนค่อยลบ"}, 409)
                        return
                    conn = get_conn(db_path)
                    n = forget_drive(conn, label)
                    conn.close()
                    if n is None:
                        self._json({"ok": False, "error": "ไม่พบ drive นี้ใน catalog"}, 404)
                    else:
                        self._json({"ok": True, "files_removed": n})
                elif self.path == "/api/reveal":
                    label = (body.get("drive") or "").strip()
                    if not label:
                        self._json({"ok": False, "error": "ต้องระบุ drive"}, 400)
                        return
                    rel = body.get("relpath")
                    if rel is None:
                        rel = folder_to_relpath(body.get("folder") or "")
                    if running_translated():
                        self._json({"ok": False, "reason": "rosetta",
                                    "error": ROSETTA_HINT}, 409)
                        return
                    conn = get_conn(db_path)
                    loc = locate_on_drive(conn, label, rel)
                    conn.close()
                    if not loc["ok"]:
                        self._json(loc, 409 if loc["reason"] == "not_plugged" else 400)
                        return
                    reveal_in_file_manager(loc["path"])
                    self._json({"ok": True, "path": loc["path"], "exact": loc["exact"]})
                elif self.path == "/api/mcp-setup":
                    try:
                        res = mcp_write_desktop_config(db_path)
                    except (ValueError, OSError) as e:
                        self._json({"ok": False, "error": str(e)}, 400)
                        return
                    self._json({"ok": True, "path": res["path"],
                                "backup": res["backup"], "others": res["others"]})
                elif self.path == "/api/drive-path":
                    label = (body.get("label") or "").strip()
                    path = (body.get("path") or "").strip()
                    if not label or not path:
                        self._json({"ok": False, "error": "ต้องใส่ทั้ง label และ path"}, 400)
                        return
                    conn = get_conn(db_path)
                    try:
                        saved = remember_drive_mount(conn, label, path)
                    except ValueError as e:
                        self._json({"ok": False, "error": str(e)}, 400)
                        return
                    finally:
                        conn.close()
                    self._json({"ok": True, "mount": saved})
                else:
                    self._json({"ok": False, "error": "not found"}, 404)
            except (BrokenPipeError, ConnectionResetError):
                pass
            except Exception as e:
                try:
                    self._json({"ok": False, "error": str(e)}, 500)
                except OSError:
                    pass

    httpd = None
    port = args.port
    for cand in range(args.port, args.port + 20):
        try:
            httpd = ThreadingHTTPServer(("127.0.0.1", cand), Handler)
            port = cand
            break
        except OSError:
            continue
    if httpd is None:
        print(f"ERROR: หา port ว่างไม่ได้ (ลอง {args.port}-{args.port + 19})")
        sys.exit(1)
    url = f"http://127.0.0.1:{port}/"
    print(f"HDD Catalog web UI: {url}")
    print("เปิดเฉพาะในเครื่องนี้ (127.0.0.1) - กด Ctrl+C เพื่อปิด")
    if getattr(args, "exit_with_parent", False):
        # HDDCAT.app runs this as a child process. If the app is force-quit or
        # crashes it never gets to terminate us, and the orphan keeps holding
        # the port and the database; getppid() flipping to 1 (or anything else)
        # means our parent is gone.
        original_ppid = os.getppid()

        def _watch_parent():
            while True:
                time.sleep(2)
                if os.getppid() != original_ppid:
                    os._exit(0)

        threading.Thread(target=_watch_parent, daemon=True).start()
    if not args.no_browser:
        threading.Timer(0.5, webbrowser.open, [url]).start()
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        print("\nปิด server แล้ว")


def main():
    p = argparse.ArgumentParser(description="HDD Catalog & Consolidation Tool")
    p.add_argument("--db", default=DB_DEFAULT)
    sub = p.add_subparsers(dest="command", required=True)

    sp = sub.add_parser("scan", help="scan a drive and catalog its files")
    sp.add_argument("drive_path")
    sp.add_argument("--label", required=True, help="unique label for this drive e.g. WD-4TB-01")
    sp.set_defaults(func=cmd_scan)

    sp = sub.add_parser("search", help="search cataloged files by name")
    sp.add_argument("keyword")
    sp.set_defaults(func=cmd_search)

    sp = sub.add_parser("report", help="summary per drive")
    sp.set_defaults(func=cmd_report)

    sp = sub.add_parser("groups", help="suggest consolidation groups across drives")
    sp.add_argument("--threshold", type=float, default=0.72)
    sp.add_argument("--min-drives", type=int, default=2)
    sp.add_argument("--by-client", action="store_true",
                     help="group by client/company instead of raw folder name - "
                          "strips dates/months first so 'FILLSTIM 25Feb' and "
                          "'2026-03-10 FILLSTIM at Sheraton' cluster together, "
                          "even on the same drive")
    sp.add_argument("--min-jobs", type=int, default=2,
                     help="(--by-client only) minimum number of matching folders to report")
    sp.add_argument("--max-token-spread", type=int, default=6,
                     help="(--by-client only) ignore a word as a matching key if it appears "
                          "in more than this many folders (filters out generic words)")
    sp.set_defaults(func=cmd_groups)

    sp = sub.add_parser("dedup", help="หาไฟล์ซ้ำจาก catalog (เทียบชื่อไฟล์+ขนาด, อ่านอย่างเดียว)")
    sp.add_argument("--min-size-mb", type=float, default=1.0,
                     help="ขนาดไฟล์ขั้นต่ำที่สนใจ (MB, default 1)")
    sp.add_argument("--limit", type=int, default=100,
                     help="จำนวนกลุ่มสูงสุดที่แสดง (default 100)")
    sp.set_defaults(func=cmd_dedup)

    sp = sub.add_parser("reclaim",
                         help="หาของที่ลบ/ย้ายได้เพื่อคืนพื้นที่ (อ่านอย่างเดียว ไม่ลบให้)")
    sp.add_argument("--junk", action="store_true", help="สรุป cache/ไฟล์ขยะที่ลบได้ (ค่าเริ่มต้น)")
    sp.add_argument("--big-old", action="store_true", help="ไฟล์ใหญ่ที่ไม่ถูกแตะมานาน")
    sp.add_argument("--by-type", action="store_true", help="พื้นที่หายไปกับไฟล์ชนิดไหน")
    sp.add_argument("--folders", action="store_true",
                     help="(--big-old) สรุปเป็นโฟลเดอร์งานแทนไฟล์เดี่ยว")
    sp.add_argument("--min-gb", type=float, default=1.0, help="(--big-old) ขนาดขั้นต่ำ GB")
    sp.add_argument("--years", type=float, default=3.0, help="(--big-old) ไม่ถูกแตะกี่ปี")
    sp.add_argument("--limit", type=int, default=100)
    sp.add_argument("--md", help="(--big-old) เขียน checklist Markdown ออกไฟล์")
    sp.add_argument("--move-plan", action="store_true",
                     help="เสนอแผนย้ายของจากไดรฟ์ที่ใกล้เต็มไปไดรฟ์ที่ยังว่าง")
    sp.add_argument("--consolidate", action="store_true",
                     help="งานชื่อเดียวกันที่กระจายอยู่หลายไดรฟ์")
    sp.add_argument("--target-free", type=float, default=15.0,
                     help="(--move-plan) อยากให้ทุกไดรฟ์เหลือที่ว่างกี่ %% (default 15)")
    sp.set_defaults(func=cmd_reclaim)

    sp = sub.add_parser("forget", help="ลบ drive ออกจาก catalog (ลบแค่ข้อมูลใน DB ไม่แตะไฟล์จริง)")
    sp.add_argument("label")
    sp.add_argument("--yes", action="store_true", help="ยืนยันการลบ")
    sp.set_defaults(func=cmd_forget)

    sp = sub.add_parser("open", help="เปิดโฟลเดอร์จริงบนไดรฟ์ที่เสียบอยู่ (Finder)")
    sp.add_argument("label")
    sp.add_argument("relpath", nargs="?", default="",
                    help="path ในไดรฟ์ตามที่เห็นใน catalog (เว้นว่าง = รากไดรฟ์)")
    sp.add_argument("--set-path", metavar="PATH",
                    help="บอก HDDCAT ว่าไดรฟ์นี้อยู่ที่ไหน โดยไม่ต้องสแกนใหม่")
    sp.set_defaults(func=cmd_open)

    sp = sub.add_parser("build-dist", help="สร้าง dist/HDDCAT.zip สำหรับแจกจ่าย")
    sp.set_defaults(func=cmd_build_dist)

    sp = sub.add_parser("mcp", help="MCP server (stdio) — ให้ AI ถามคลังไฟล์ได้โดยตรง")
    sp.add_argument("--setup", action="store_true",
                    help="แสดงวิธีต่อกับ Claude แทนการรัน server")
    sp.add_argument("--desktop", action="store_true",
                    help="ใช้กับ --setup: เขียน config ให้ Claude Desktop เลย (สำรองของเดิมไว้)")
    sp.set_defaults(func=lambda a: cmd_mcp_setup(a) if a.setup else cmd_mcp(a))

    sp = sub.add_parser("serve", help="เปิด local web UI (127.0.0.1 เท่านั้น)")
    sp.add_argument("--port", type=int, default=8765)
    sp.add_argument("--no-browser", action="store_true",
                     help="ไม่ต้องเปิด browser อัตโนมัติ")
    sp.add_argument("--exit-with-parent", action="store_true",
                     help="ปิดตัวเองเมื่อโปรเซสแม่หายไป (HDDCAT.app ใช้ตอนเรียก server)")
    sp.set_defaults(func=cmd_serve)

    sp = sub.add_parser("export-folders-csv",
                         help="export folder-level rollup (grouped by top folder) - much shorter than full file list")
    sp.add_argument("output")
    sp.add_argument("--depth", type=int, default=1,
                     help="how many path levels deep to group by (default 1 = top-level folder)")
    sp.add_argument("--smart-depth", action="store_true",
                     help="auto-skip a leading year-only folder (e.g. '2025/JobA' -> 'JobA') "
                          "so flat drives and year-wrapped drives both show job folders correctly")
    sp.add_argument("--sort", choices=["client", "size"], default="client",
                     help="(smart-depth only) client=group by client then date (default), "
                          "size=largest first")
    sp.set_defaults(func=cmd_export_folders_csv)

    sp = sub.add_parser("export-csv", help="export full catalog as a CSV file")
    sp.add_argument("output", help="output path e.g. catalog.csv")
    sp.set_defaults(func=cmd_export_csv)

    sp = sub.add_parser("export-obsidian", help="export catalog as Obsidian notes")
    sp.add_argument("vault_folder")
    sp.set_defaults(func=cmd_export_obsidian)

    args = p.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
