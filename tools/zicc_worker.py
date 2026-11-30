"""Persistent worker pool for zicc.exe --worker to avoid per-TU process spawns."""
import atexit
import os
from pathlib import Path
import queue
import subprocess
import threading
import time

SENTINEL = '<<ZICC_JOB_DONE>>'
_CREATE_NO_WINDOW = getattr(subprocess, 'CREATE_NO_WINDOW', 0)


class _ZiccWorkerProcess:
    def __init__(self, compiler, env):
        self.compiler = Path(compiler).resolve()
        self.alive = True
        self._cwd = None
        self._stderr_queue = queue.Queue()
        self._proc = subprocess.Popen(
            [str(self.compiler), '--worker'],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding='utf-8',
            errors='replace',
            bufsize=1,
            env=env,
            creationflags=_CREATE_NO_WINDOW,
        )
        self._reader = threading.Thread(target=self._drain_stderr, daemon=True)
        self._reader.start()

    def _drain_stderr(self):
        stream = self._proc.stderr

        try:
            for line in stream:
                self._stderr_queue.put(line)
        finally:
            self._stderr_queue.put(None)

    def _collect_stderr(self, until_eof=False):
        lines = []

        while True:
            item = self._stderr_queue.get()

            if item is None:
                self.alive = False
                break

            if not until_eof:
                stripped = item.rstrip('\r\n')

                if stripped == SENTINEL:
                    break

                if stripped.endswith(SENTINEL):
                    prefix = stripped[:-len(SENTINEL)]

                    if prefix:
                        lines.append(prefix)

                    break

            lines.append(item)

        return ''.join(lines)

    def run_job(self, args, cwd):
        cwd_str = str(Path(cwd).resolve())

        try:
            if cwd_str != self._cwd:
                self._proc.stdin.write(f'CWD {cwd_str}\n')
                self._cwd = cwd_str

            self._proc.stdin.write(f'JOB {len(args)}\n')

            for arg in args:
                self._proc.stdin.write(f'{arg}\n')

            self._proc.stdin.flush()
            status = self._proc.stdout.readline()
        except OSError:
            self.alive = False
            stderr = self._collect_stderr(until_eof=True)
            rc = self._proc.wait()
            return (rc if rc else 1), '', stderr

        if not status:
            self.alive = False
            stderr = self._collect_stderr(until_eof=True)
            rc = self._proc.wait()
            return (rc if rc else 1), '', stderr

        parts = status.strip().split()
        rc = int(parts[1]) if len(parts) >= 2 and parts[1].isdigit() else (0 if parts and parts[0] == 'OK' else 1)
        stderr = self._collect_stderr(until_eof=False)

        if rc != 0:
            # Respawn after errors so any unwound state or memory is discarded
            self.close()

        return rc, '', stderr

    def close(self):
        self.alive = False

        if self._proc.poll() is None:
            try:
                self._proc.stdin.write('QUIT\n')
                self._proc.stdin.flush()
                self._proc.stdin.close()
                self._proc.wait(timeout=2)
            except (OSError, subprocess.TimeoutExpired):
                self._proc.kill()
                self._proc.wait()


_LOCK = threading.Lock()
_IDLE = {}


def _can_use_worker(args, effective_env):
    if effective_env.get('ZICC_WORKER', '1') == '0':
        return False

    for arg in args:
        if '\n' in arg or '\r' in arg:
            return False

    return True


def run_zicc(compiler, args, cwd, env=None):
    """Run one zicc compile via a persistent worker, returning CompletedProcess or None if unsupported."""
    str_args = [str(a) for a in args]
    effective_env = dict(os.environ if env is None else env)

    if not _can_use_worker(str_args, effective_env):
        return None

    compiler_path = Path(compiler).resolve()
    ir_verify = effective_env.get('ZICC_IR_VERIFY', '')
    pool_key = (str(compiler_path), ir_verify)
    started = time.perf_counter()

    with _LOCK:
        bucket = _IDLE.get(pool_key)
        worker = bucket.pop() if bucket else None

    if worker is None or not worker.alive:
        worker = _ZiccWorkerProcess(compiler_path, effective_env)

    rc, stdout, stderr = worker.run_job(str_args, cwd)

    if worker.alive:
        with _LOCK:
            _IDLE.setdefault(pool_key, []).append(worker)

    _record_profile(time.perf_counter() - started)
    return subprocess.CompletedProcess([str(compiler), *str_args], rc, stdout, stderr)


def _record_profile(elapsed):
    if not os.environ.get('ZICC_LAUNCH_PROFILE_DIR'):
        return

    try:
        import launch_profiler

        with launch_profiler._LOCK:
            launch_profiler._COUNTS['zicc.exe:worker'] = launch_profiler._COUNTS.get('zicc.exe:worker', 0) + 1
            launch_profiler._SECONDS['zicc.exe:worker'] = launch_profiler._SECONDS.get('zicc.exe:worker', 0.0) + elapsed
    except ImportError:
        pass


def close_all():
    with _LOCK:
        workers = [w for bucket in _IDLE.values() for w in bucket]
        _IDLE.clear()

    for worker in workers:
        worker.close()


atexit.register(close_all)
