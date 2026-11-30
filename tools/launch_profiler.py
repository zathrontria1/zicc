"""Opt-in subprocess launch profiler for check runs and build-rom."""
import atexit
import json
import os
from pathlib import Path
import subprocess
import threading
import time

_INSTALLED = False
_LOCK = threading.Lock()
_COUNTS = {}
_SECONDS = {}


def _classify(command):
    if isinstance(command, (list, tuple)) and command:
        exe = Path(str(command[0])).name.lower()

        if exe.startswith('python') and len(command) > 1:
            return 'py:' + Path(str(command[1])).name

        return exe

    text = str(command).strip()
    return Path(text.split()[0]).name.lower() if text else 'unknown'


def _flush():
    profile_dir = os.environ.get('ZICC_LAUNCH_PROFILE_DIR')

    if not profile_dir:
        return

    with _LOCK:
        if not _COUNTS:
            return

        payload = {
            'job': os.environ.get('ZICC_CACHE_EVENT_JOB', 'process'),
            'pid': os.getpid(),
            'tools': {
                name: {'count': _COUNTS[name], 'seconds': round(_SECONDS[name], 6)}
                for name in sorted(_COUNTS)
            },
        }

    out_dir = Path(profile_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    target = out_dir / f'{os.getpid()}-{time.time_ns()}.json'
    target.write_text(json.dumps(payload), encoding='utf-8')


def install():
    global _INSTALLED

    if _INSTALLED or not os.environ.get('ZICC_LAUNCH_PROFILE_DIR'):
        return

    _INSTALLED = True
    orig_run = subprocess.run

    def traced_run(command, *args, **kwargs):
        label = _classify(command)
        started = time.perf_counter()

        try:
            return orig_run(command, *args, **kwargs)
        finally:
            elapsed = time.perf_counter() - started

            with _LOCK:
                _COUNTS[label] = _COUNTS.get(label, 0) + 1
                _SECONDS[label] = _SECONDS.get(label, 0.0) + elapsed

    subprocess.run = traced_run
    atexit.register(_flush)
