"""Finite diagnostics for the fixed R table. Standard library only, Python 3.10+."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, deque
from pathlib import Path

STATES = "ABCDEFGHIJKLMNOPQR"
UNDEFINED = "---"
SYMBOLS = ["".join(t) for t in itertools.product("01", "LR", STATES)] + [UNDEFINED]
TARGET = {0, 1, 2, 4, 5, 6}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read_table(repo):
    raw = (repo / "machine.json").read_bytes().replace(b"\r\n", b"\n")
    check(hashlib.sha256(raw).hexdigest() ==
          "dcf3b5ce323c02eab325d15223561a9f0ba499efeeff17e280e5bb865980f8e5",
          "unexpected machine.json")
    rows = json.loads(raw)["rows"]
    return {s + str(b): rows[s][b] for s in STATES for b in (0, 1)}


def configs(table, state, ones, limit):
    head = 0
    for time in range(limit + 1):
        key = state + str(int(head in ones))
        yield time, key, head, ones
        action = table[key]
        if action == UNDEFINED:
            return
        w, d, state = action
        if w == "1":
            ones.add(head)
        else:
            ones.discard(head)
        head += 1 if d == "R" else -1


def forward(table, state, initial, limit, *, boot):
    """An inconclusive bound is never evidence. Local windows overapproximate boot."""
    past = []
    for t, key, h, tape in configs(table, state, initial, limit):
        image = {i-h for i in tape}
        if boot and image & set(range(7)) == TARGET:
            return "window", t
        if table[key] == UNDEFINED:
            return "halt", (t if boot else (key[0], image))
        for j, (old_key, start, old_image) in enumerate(past):
            if key != old_key:
                continue
            if old_image == image:
                return "repeat", t
            if h == start:
                continue
            sign = 1 if h > start else -1
            bound = min(sign*(x-start) for _, x, _ in past[j:]) + (min(0, 6*sign) if boot else 0)
            if all(sign*i < bound for i in old_image ^ image):
                return "drift", t
        past.append((key, h, image))
    return "unknown", limit


def blank(table, state, limit=65):
    return forward(table, state, set(), limit, boot=True)


def inputs(state, head, tape):
    # The head before the last step was one cell away. The bit at
    # that cell in the final tape is the bit just written.
    for d, pos in (("R", head-1), ("L", head+1)):
        yield str(int(pos in tape)) + d + state, pos


def preimages(table, target):
    state, head, tape = target
    for action, pos in inputs(state, head, tape):
        for key, value in table.items():
            if value == action:
                before = tape | {pos} if key[1] == "1" else tape - {pos}
                yield key[0], pos, before


def closure(table, stop="E", q=2):
    """All backwards ancestors of H(q+1) at absolute head 0, including itself."""
    seen, pending = set(), [(stop, 0, frozenset({-1} | set(range(1, q+2))))]
    while pending:
        c = pending.pop()
        if c not in seen:
            seen.add(c)
            pending.extend(preimages(table, c))
            check(len(seen) < 100, "unexpectedly large predecessor closure")
    return seen


def pair(p, q):
    return set(range(p+1)) | set(range(p+2, p+q+3))


def coverage(table, p, q, dest, time):
    used = set()
    for t, key, h, tape in configs(table, "O", pair(p, q), time):
        if t == time:
            check(key[0] == "O" and {x-h for x in tape} == pair(*dest), "wrong endpoint")
            return used
        used.add(key)
    raise ValueError("halted too soon")


def ancestors(table, state, bits, source, cap=120):
    """Possible input states. Retain ALL candidates on an incomplete reverse search."""
    queue = deque([(state, 0, frozenset(bits))])
    seen, candidates = set(), set()
    while queue:
        c = queue.popleft()
        if c in seen:
            continue
        if len(seen) == cap:
            return set(STATES)
        seen.add(c)
        s, h, tape = c
        if len(source) == len(tape) and all(i+h in tape for i in source):
            candidates.add(s)
        queue.extend(preimages(table, c))
    return candidates


def row_obstruction(base, moves):
    # Both cells are changed here. The radius-one part was checked separately.
    counts = Counter()
    for row in STATES:
        for x, y in itertools.product(SYMBOLS, repeat=2):
            if x == base[row+"0"] or y == base[row+"1"]:
                continue
            counts["tables"] += 1
            if row == "E":
                # No undefined zero cell remains, including when E1 is undefined.
                counts["no stop"] += 1
                continue
            if x != UNDEFINED and x not in moves and y not in moves:
                counts["last edit"] += 1
                continue
            table = base | {row+"0": x, row+"1": y}
            if all(blank(table, s, 150)[0] in {"halt", "drift", "repeat"} for s in STATES):
                counts["blank"] += 1
                continue
            stops = {"E", row} if x == UNDEFINED else {"E"}
            options = {(e, z) for z in stops
                       for e in ancestors(table, z, {-1, 1, 2, 3}, pair(1, 2)) if e != z}
            if not options:
                counts["boundary backwards"] += 1
                continue
            for p, q, a, b in [(2, 2, 4, 2), (2, 4, 1, 5)]:
                options = {(e, z) for e, z in options
                           if e in ancestors(table, e, pair(a, b), pair(p, q))}
            if not options:
                counts["pairs backwards"] += 1
                continue
            for q in (2, 3):
                expected = {-1} | set(range(1, q+2))
                keep = set()
                for e, z in options:
                    kind, result = forward(table, e, pair(1, q), 30, boot=False)
                    if kind == "unknown" or (kind == "halt" and result == (z, expected)):
                        keep.add((e, z))
                options = keep
            check(not options, ("unresolved row", row, x, y, options))
            counts["boundary forwards"] += 1
    check(counts["tables"] == 18*72**2, "missing double changes")
    check(sum(counts.values()) == counts["tables"]*2, "missing certificate")
    print("Additional same-row changes:", dict(counts))


def main(repo):
    base = read_table(repo)
    defined = {k for k, v in base.items() if v != UNDEFINED}
    check(set(base) - defined == {"E0"}, "unexpected halt row")
    check(coverage(base, 3, 5, (8,2), 206) == defined, "coverage mismatch")
    check(coverage(base, 2, 2, (4,2), 52) | coverage(base, 4, 2, (3,3), 56) == defined,
          "coverage mismatch")
    print("All 35 instructions used by C(3,5), and also by C(2,2) + C(4,2).")
    # A second undefined cell can only truncate a blank run. Filling E0
    # removes all halts. For all other edits, stop must still be E.
    for s in STATES:
        check(blank(base, s)[0] in {"drift", "repeat", "halt"}, "original run inconclusive")
    before = closure(base)
    check({(s, h, tuple(sorted(t))) for s, h, t in before} ==
          {("E",0,(-1,1,2,3)), ("M",-1,(-1,1,2,3)), ("B",0,(-1,1,2,3))},
          "unexpected predecessors")
    check(all(len(t) != len(pair(1,2)) for _, _, t in before), "input is an ancestor")
    # If C(1,2) ever reaches H(3), consider the *last* edited step.
    moves = {a for c in before for a, _ in inputs(*c)}
    check(moves == set("1RE 1LE 0LM 0RM 1RB 1LB".split()), "wrong last edits")
    counts = Counter()
    maximum = 0
    for key, new in itertools.product(sorted(defined), sorted(moves)):
        if new == base[key]:
            continue
        for start in STATES:
            kind, t = blank(base | {key: new}, start)
            check(kind in {"drift", "repeat", "halt"}, (key, new, start, kind, t))
            counts[kind] += 1
            maximum = max(maximum, t)
    check(sum(counts.values()) == 208 * 18, "incomplete")
    print(f"Last-edit filter: 208 of {len(base)*(len(SYMBOLS)-1)} changes, 18 starts each.")
    print(f"{dict(counts)}, latest certificate at step {maximum}.")
    row_obstruction(base, moves)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="path to the pinned goldbach-18-one-mark checkout")
    main(parser.parse_args().repo)
