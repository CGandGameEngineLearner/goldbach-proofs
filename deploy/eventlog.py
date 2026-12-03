"""Hourly rotating JSONL event log for errors and exceptions.

Writes to STATE_DIRECTORY/logs/events-YYYYmmdd-HH.jsonl. One JSON object per line, so
the files merge by simple concatenation and stay readable without a parser. No rotation
cleanup: files accumulate until an operator removes them.
"""

import json
import os
import time
import traceback
from pathlib import Path
from threading import Lock

MAX_MESSAGE = 2000
MAX_TRACEBACK = 8000


def _clip(text, limit):
    text = "" if text is None else str(text)
    return text if len(text) <= limit else text[:limit] + f"...[{len(text) - limit} more]"


class EventLog:
    """Append-only writer that switches file every hour. Never raises into a request."""

    def __init__(self, directory):
        self._directory = Path(directory)
        self._lock = Lock()
        self._hour = None
        self._handle = None
        self._failures = 0
        try:
            # 0o700: the log may contain exception text, so keep it owner-only.
            self._directory.mkdir(parents=True, exist_ok=True, mode=0o700)
        except OSError:
            self._record_failure()

    def path_for(self, when=None):
        return self._directory / time.strftime("events-%Y%m%d-%H.jsonl", time.gmtime(when))

    def write(self, kind, message, *, status=None, method=None, path=None, error=None,
              when=None, traceback_text=True):
        try:
            record = {"at": when if when is not None else time.time(), "kind": kind,
                      "message": _clip(message, MAX_MESSAGE)}
            if status is not None:
                record["status"] = status
            if method is not None:
                record["method"] = method
            if path is not None:
                # Paths may carry query strings with tokens; keep only the route.
                record["path"] = _clip(str(path).partition("?")[0], 300)
            if error is not None:
                record["error"] = _clip(error, MAX_MESSAGE)
                if traceback_text:
                    try:
                        formatted = traceback.format_exc()
                        if formatted.startswith("NoneType: None"):
                            # Called outside an except block: render the exception itself.
                            formatted = "".join(
                                traceback.format_exception(type(error), error, error.__traceback__))
                    except Exception:
                        formatted = f"{type(error).__name__}: {error}"
                    record["traceback"] = _clip(formatted, MAX_TRACEBACK)
            line = json.dumps(record, ensure_ascii=False, default=str) + "\n"
            with self._lock:
                hour = time.strftime("%Y%m%d-%H", time.gmtime(record["at"]))
                if hour != self._hour:
                    self._reopen(hour)
                if self._handle is not None:
                    try:
                        self._handle.write(line)
                        self._handle.flush()
                    except OSError:
                        try:
                            self._handle.close()
                        except OSError:
                            pass
                        self._handle = None
                        self._hour = None
                        raise
        except Exception:
            self._record_failure()
            try:
                os.write(2, b"goldbach event log write failed\n")
            except OSError:
                pass
            pass

    def _record_failure(self):
        try:
            with self._lock:
                self._failures += 1
        except Exception:
            pass

    @property
    def failures(self):
        with self._lock:
            return self._failures

    def _reopen(self, hour):
        if self._handle is not None:
            try:
                self._handle.close()
            except OSError:
                pass
            self._handle = None
        try:
            # 0o600: the log may contain exception text, so keep it owner-only.
            descriptor = os.open(self._directory / f"events-{hour}.jsonl",
                                 os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o600)
            self._handle = os.fdopen(descriptor, "a", encoding="utf-8")
        except OSError:
            # Leave _hour unset so the next write retries instead of dropping the whole hour.
            self._handle = None
            self._hour = None
            self._failures += 1
            return
        self._hour = hour

    def close(self):
        with self._lock:
            if self._handle is not None:
                try:
                    self._handle.close()
                except OSError:
                    pass
                self._handle = None


def _default_log():
    state = os.environ.get("STATE_DIRECTORY")
    return EventLog(Path(state) / "logs") if state else EventLog(Path("logs"))


EVENTS = _default_log()
