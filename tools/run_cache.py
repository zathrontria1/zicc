"""Content-addressed cache of deterministic emulator runs.

An emulator run is fully determined by the emulator build, its configuration,
the ROM bytes and the Lua script text (RAM power-on state is fixed to zeros), so
a run whose inputs are byte-identical to an earlier successful run returns that
run's recorded output instead of emulating again. The calling test still builds
its ROM and evaluates every assertion on the returned output: only emulation of
an unchanged ROM is skipped.

Scripts that read or write files, use time or randomness, or take savestates are never cached. PNG screenshots encoded in stdout are retained with the log. Only runs that completed as the caller expected
are stored, never failures or timeouts.

ZICC_RUN_CACHE=0 disables the cache (make check CHECK_NO_CACHE=1).
ZICC_RUN_CACHE_DIR overrides build/run-cache.
ZICC_RUN_CACHE_LOG names a file that receives one 'hit'/'miss'/'bypass' line
per run, so verification evidence records which results were reused.
The verification runner uses one SQLite file for counts across child processes.
"""
import atexit
import hashlib
import json
import os
import re
import sqlite3
from contextlib import closing
from pathlib import Path
import tempfile
import threading

ROOT = Path(__file__).resolve().parents[1]
# Bump to invalidate every entry when the key or stored format changes
VERSION = 1
UNCACHEABLE = re.compile(r"\b(?:io\s*\.|os\s*\.|math\s*\.\s*random\b|dofile\b|require\b|loadfile\b|\w*Savestate\w*)")
_hashes = {}
_lock = threading.Lock()
_pending_counts = {}
_pending_events = []
_flush_registered = False

_seed = os.environ.get('ZICC_FILE_HASH_CACHE')
if _seed:
    try:
        for _path, _entry in json.loads(_seed).items():
            _hashes[(_path, _entry[0], _entry[1])] = _entry[2]
    except (ValueError, TypeError, KeyError, IndexError):
        pass


def _flush_records():
    with _lock:
        counts = dict(_pending_counts)
        events = list(_pending_events)
        _pending_counts.clear()
        _pending_events.clear()
    if not counts and not events:
        return
    by_db = {}
    for (database, job, kind), delta in counts.items():
        by_db.setdefault(database, ([], []))[0].append((job, kind, delta))
    for database, job, kind, digest, label in events:
        by_db.setdefault(database, ([], []))[1].append((job, kind, digest, label))
    for database, (count_rows, event_rows) in by_db.items():
        if not Path(database).exists():
            continue
        with closing(sqlite3.connect(database, timeout=60)) as connection, connection:
            if count_rows:
                connection.executemany(
                    'INSERT INTO counts VALUES (?, ?, ?) '
                    'ON CONFLICT(job, kind) DO UPDATE SET count = count + excluded.count',
                    count_rows)
            if event_rows:
                connection.executemany('INSERT INTO events VALUES (?, ?, ?, ?)', event_rows)


def enabled():
    return os.environ.get('ZICC_RUN_CACHE', '1') != '0'


def directory():
    return Path(os.environ.get('ZICC_RUN_CACHE_DIR', ROOT / 'build/run-cache'))


def file_sha256(path):
    path = Path(path).resolve()
    stat = path.stat()
    marker = (str(path), stat.st_mtime_ns, stat.st_size)
    with _lock:
        if marker not in _hashes:
            _hashes[marker] = hashlib.sha256(path.read_bytes()).hexdigest()
        return _hashes[marker]


def seed_file_sha256(path, digest):
    path = Path(path).resolve()
    stat = path.stat()
    marker = (str(path), stat.st_mtime_ns, stat.st_size)
    with _lock:
        _hashes[marker] = digest


def cacheable_script(text):
    # Prompt screenshots are returned as PNG hex in the cached stdout itself;
    # the caller recreates and validates every image on both hits and misses
    if 'takeScreenshot' in text and not ("print('PNG '" in text and "png:gsub" in text):return False
    return UNCACHEABLE.search(text) is None


def key(**parts):
    return hashlib.sha256(json.dumps(dict(parts, version=VERSION), sort_keys=True).encode()).hexdigest()


def record(kind, label, digest=''):
    global _flush_registered
    database = os.environ.get('ZICC_CACHE_EVENT_DB')
    if database:
        job = os.environ['ZICC_CACHE_EVENT_JOB']
        trace = os.environ.get('ZICC_CACHE_TRACE') == '1'
        with _lock:
            key_tuple = (database, job, kind)
            _pending_counts[key_tuple] = _pending_counts.get(key_tuple, 0) + 1
            if trace:
                _pending_events.append((database, job, kind, digest, label))
            if not _flush_registered:
                atexit.register(_flush_records)
                _flush_registered = True
        return
    log = os.environ.get('ZICC_RUN_CACHE_LOG')
    if log:
        with _lock, open(log, 'a', encoding='utf-8') as stream:
            stream.write(f'{kind} {digest[:16]} {label}\n')


def get(digest, label, *, record_miss=True):
    path = directory() / digest[:2] / (digest + '.json')
    try:
        value = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        if record_miss:
            record('miss', label, digest)
        return None
    record('hit', label, digest)
    return value


def put(digest, value):
    folder = directory() / digest[:2]
    folder.mkdir(parents=True, exist_ok=True)
    # Atomic: concurrent workers may store the same entry
    handle, temporary = tempfile.mkstemp(dir=folder, suffix='.tmp')
    with os.fdopen(handle, 'w', encoding='utf-8') as stream:
        json.dump(value, stream)
    os.replace(temporary, folder / (digest + '.json'))
