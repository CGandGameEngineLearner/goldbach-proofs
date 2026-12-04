"""Queueing policy abstraction and user/problem round-robin scheduler for CI dispatch."""

from __future__ import annotations

import os
from abc import ABC, abstractmethod
from collections import OrderedDict, deque
from dataclasses import dataclass

DEFAULT_POLICY_NAME = "round_robin"


@dataclass(frozen=True)
class QueuedJob:
    """Normalized pending CI job ready to enter a lane's queueing policy."""

    job_id: int
    kind: str
    sha: str
    pr: int
    trigger: str
    name: str
    lane: str
    user: str
    problem: str
    dedup: bool = True


class DispatchQueuePolicy(ABC):
    """Strategy interface for ordering, deduplicating, and selecting pending CI jobs."""

    @abstractmethod
    def enqueue(self, job: QueuedJob) -> list[QueuedJob]:
        """Add a pending job and return any older pending jobs superseded by it."""

    @abstractmethod
    def peek_next(self) -> QueuedJob | None:
        """Inspect the next candidate job without modifying queue state."""

    @abstractmethod
    def pop_next(self) -> QueuedJob | None:
        """Pop the next job to dispatch and advance scheduling fairness state."""

    @abstractmethod
    def skip_next(self) -> QueuedJob | None:
        """Drop the current head job for this cycle without consuming a user's turn."""

    @abstractmethod
    def is_empty(self) -> bool:
        """Return True when no pending jobs remain in the queue."""

    @abstractmethod
    def __len__(self) -> int:
        """Return the number of pending jobs currently held by the queue."""

    def snapshot_state(self) -> object:
        """Return JSON-serializable state to persist across oneshot dispatch cycles."""
        return None

    def restore_state(self, state: object) -> None:
        """Restore persisted state from an earlier dispatch cycle before enqueuing jobs."""


class FifoQueuePolicy(DispatchQueuePolicy):
    """Legacy FIFO queueing policy without per-user fairness or deduplication."""

    def __init__(self) -> None:
        self._items: deque[QueuedJob] = deque()

    def enqueue(self, job: QueuedJob) -> list[QueuedJob]:
        self._items.append(job)
        return []

    def peek_next(self) -> QueuedJob | None:
        return self._items[0] if self._items else None

    def pop_next(self) -> QueuedJob | None:
        return self._items.popleft() if self._items else None

    def skip_next(self) -> QueuedJob | None:
        return self._items.popleft() if self._items else None

    def is_empty(self) -> bool:
        return not self._items

    def __len__(self) -> int:
        return len(self._items)


class UserProblemRoundRobinPolicy(DispatchQueuePolicy):
    """Two-level ordered-map round-robin queue: user -> (problem -> QueuedJob).

    - Outer OrderedDict: one entry per active user in round-robin turn order.
    - Inner OrderedDict: one entry per pending problem for that user in arrival order.
    - Re-submitting the same (user, problem) when ``dedup=True`` overwrites the older
      pending job in place and reports the older job as superseded.
    - ``pop_next()`` pops the oldest pending problem from the front user, deletes the
      user entry as soon as their inner map becomes empty, or rotates the user to the
      back of the outer map for round-robin fairness.
    """

    def __init__(self) -> None:
        self._users: OrderedDict[str, OrderedDict[str, QueuedJob]] = OrderedDict()
        self._restored_user_order: list[str] = []
        self._order_pending = False
        self._count = 0

    def _apply_restored_order(self) -> None:
        if not self._order_pending:
            return
        self._order_pending = False
        if not self._restored_user_order or not self._users:
            self._restored_user_order = []
            return
        reordered: OrderedDict[str, OrderedDict[str, QueuedJob]] = OrderedDict()
        for user_key in self._restored_user_order:
            problems = self._users.pop(user_key, None)
            if problems:
                reordered[user_key] = problems
        for user_key, problems in self._users.items():
            reordered[user_key] = problems
        self._users = reordered
        self._restored_user_order = []

    def restore_state(self, state: object) -> None:
        if isinstance(state, dict):
            raw_order = state.get("user_order")
        elif isinstance(state, list):
            raw_order = state
        else:
            raw_order = None
        if isinstance(raw_order, list):
            seen: set[str] = set()
            order: list[str] = []
            for item in raw_order:
                if isinstance(item, str) and item not in seen:
                    seen.add(item)
                    order.append(item)
            self._restored_user_order = order
            self._order_pending = bool(order)

    def snapshot_state(self) -> dict[str, list[str]]:
        self._apply_restored_order()
        return {"user_order": list(self._users.keys())}

    def enqueue(self, job: QueuedJob) -> list[QueuedJob]:
        problems = self._users.get(job.user)
        if problems is None:
            problems = OrderedDict()
            self._users[job.user] = problems
        problem_key = job.problem if job.dedup else f"{job.problem}#job:{job.job_id}"
        existing = problems.get(problem_key)
        if existing is not None:
            if job.job_id > existing.job_id:
                problems[problem_key] = job
                return [existing]
            if job.job_id < existing.job_id:
                return [job]
            return []
        problems[problem_key] = job
        self._count += 1
        return []

    def peek_next(self) -> QueuedJob | None:
        self._apply_restored_order()
        if not self._users:
            return None
        problems = next(iter(self._users.values()))
        return next(iter(problems.values()))

    def pop_next(self) -> QueuedJob | None:
        self._apply_restored_order()
        if not self._users:
            return None
        user_key, problems = next(iter(self._users.items()))
        _, job = problems.popitem(last=False)
        self._count -= 1
        if not problems:
            del self._users[user_key]
        else:
            self._users.move_to_end(user_key, last=True)
        return job

    def skip_next(self) -> QueuedJob | None:
        self._apply_restored_order()
        if not self._users:
            return None
        user_key, problems = next(iter(self._users.items()))
        _, job = problems.popitem(last=False)
        self._count -= 1
        if not problems:
            del self._users[user_key]
        return job

    def is_empty(self) -> bool:
        return self._count == 0

    def __len__(self) -> int:
        return self._count

    def user_order(self) -> list[str]:
        """Return active users in current round-robin order (for inspection/tests)."""
        self._apply_restored_order()
        return list(self._users.keys())


_POLICIES: dict[str, type[DispatchQueuePolicy]] = {
    "round_robin": UserProblemRoundRobinPolicy,
    "user_round_robin": UserProblemRoundRobinPolicy,
    "fifo": FifoQueuePolicy,
}


def configured_policy_name() -> str:
    """Read the configured queueing policy name from the environment."""
    raw = os.environ.get("GOLDBACH_DISPATCH_QUEUE_POLICY", DEFAULT_POLICY_NAME).strip().lower()
    return raw or DEFAULT_POLICY_NAME


def build_policy(name: str | None = None) -> DispatchQueuePolicy:
    """Instantiate a queueing policy by name (defaulting to the configured policy)."""
    key = configured_policy_name() if name is None else name.strip().lower()
    policy_cls = _POLICIES.get(key)
    if policy_cls is None:
        valid = ", ".join(sorted(_POLICIES))
        raise ValueError(f"Unknown dispatch queue policy {key!r}; expected one of: {valid}")
    return policy_cls()
