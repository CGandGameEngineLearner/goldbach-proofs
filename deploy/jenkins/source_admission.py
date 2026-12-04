"""Admission for the memory-bounded source stage of formal proof checks."""

import time
from collections import Counter
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from threading import Condition

CAPACITY = 12
UNIT_GIB = 16
GRH_UNITS = 3


class ProofCancelled(RuntimeError):
    """A later revision stopped this proof before a final result."""


def available_gib():
    with Path("/proc/meminfo").open() as stream:
        for line in stream:
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) / (1024 * 1024)
    raise RuntimeError("Linux did not report MemAvailable")


@dataclass(eq=False)
class Request:
    units: int
    gap: str
    fast: bool
    throttled: bool
    since: float


class SourceBudget:
    def __init__(self, *, memory=available_gib, reserve_gib=16, clock=time.monotonic, aging=60):
        self.changed = Condition()
        self.waiting = []
        self.running = Counter()
        self.used = self.throttled = 0
        self.memory = memory
        self.reserve_gib = reserve_gib
        self.clock = clock
        self.aging = aging

    def next_request(self):
        eligible = [r for r in self.waiting if not r.throttled or self.throttled < 2]
        if not eligible or self.used == CAPACITY:
            return None
        free = min(CAPACITY - self.used, (self.memory() - self.reserve_gib) // UNIT_GIB)
        now = self.clock()
        aged = [r for r in eligible if now - r.since >= self.aging]
        if aged:
            # Save the next releases for the oldest request. A stream of one-unit
            # jobs must not keep a three-unit request waiting indefinitely.
            return aged[0] if aged[0].units <= free else None
        fitting = [r for r in eligible if r.units <= free]
        return min(fitting, key=lambda r: (not r.fast, self.running[r.gap], r.since), default=None)

    @contextmanager
    def slot(self, grh, gap, *, fast=False, throttled=False, cancelled=None):
        request = Request(GRH_UNITS if grh else 1, gap, fast, throttled, self.clock())
        with self.changed:
            self.waiting.append(request)
            try:
                while True:
                    if cancelled is not None and cancelled.is_set():
                        raise ProofCancelled("Source admission was cancelled")
                    if self.next_request() is request:
                        break
                    self.changed.wait(2)
                self.used += request.units
                self.running[gap] += 1
                self.throttled += int(throttled)
            finally:
                self.waiting.remove(request)
                self.changed.notify_all()
        try:
            yield
        finally:
            with self.changed:
                self.used -= request.units
                self.throttled -= int(throttled)
                self.running[gap] -= 1
                if not self.running[gap]:
                    del self.running[gap]
                self.changed.notify_all()
