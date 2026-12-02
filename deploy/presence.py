"""Aggregate visitor and host statistics for the public website."""

import os
import sqlite3
import time
from collections import OrderedDict
from pathlib import Path
from threading import Lock


def cpu_times():
    with open("/proc/stat", encoding="ascii") as stat:
        # Guest ticks are already included in user and nice.
        ticks = [int(x) for x in stat.readline().split()[1:9]]
    return sum(ticks), ticks[3] + ticks[4]


def host_load():
    """Sample the Linux host independently of any HTTP request."""
    total_before, idle_before = cpu_times()
    time.sleep(1)
    total, idle = cpu_times()
    elapsed = total - total_before
    busy = round(100 * (1 - (idle - idle_before) / elapsed)) if elapsed > 0 else None
    memory = {}
    for line in Path("/proc/meminfo").read_text(encoding="ascii").splitlines():
        key, _, value = line.partition(":")
        if key in ("MemTotal", "MemAvailable"):
            memory[key] = int(value.split()[0])
    return dict(cpu_percent=busy, cpus=os.cpu_count(), load_1m=round(os.getloadavg()[0], 2),
                used_mib=(memory["MemTotal"] - memory["MemAvailable"]) // 1024,
                total_mib=memory["MemTotal"] // 1024, sampled_at=int(time.time()))


class SitePresence:
    window = 90
    capacity = 32768

    def __init__(self, desks):
        self.desks = tuple(desks)
        self.visitors = OrderedDict()
        self.lock = Lock()
        self.agent_lock = Lock()
        self.agent_count = None
        self.refresh_at = 0

    def visitor_count(self, visitor=None):
        with self.lock:
            now = time.monotonic()
            while self.visitors and next(iter(self.visitors.values())) <= now - self.window:
                self.visitors.popitem(last=False)
            if visitor is not None:
                self.visitors[visitor] = now
                self.visitors.move_to_end(visitor)
                if len(self.visitors) > self.capacity:
                    self.visitors.popitem(last=False)
            return len(self.visitors)

    def snapshot(self, visitor=None):
        visitors = self.visitor_count(visitor)

        # One small read per desk per ten seconds, shared by all visitors.
        with self.agent_lock:
            if time.monotonic() >= self.refresh_at:
                wall_time = int(time.time())
                count = 0
                try:
                    for desk in self.desks:
                        with desk.transaction() as conn:
                            count += conn.execute("""
                                SELECT COUNT(*) FROM goldbach_leases
                                WHERE submitted_at IS NULL AND released_at IS NULL
                                  AND finished_at IS NULL AND expires_at > ?
                            """, (wall_time,)).fetchone()[0]
                    self.agent_count = count
                except sqlite3.Error:
                    self.agent_count = None
                self.refresh_at = time.monotonic() + 10
            return {"visitors": visitors, "agents": self.agent_count, "window_seconds": self.window}
