"""Exclude two changed cells in distinct rows of the one-mark table.

No bounded search may discard a case on timeout. See Obstruction.md for the
infinite-run arguments and Exceptions.lean for the four final entry choices.
"""
from __future__ import annotations

import argparse
import itertools
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path

from one_edit import (STATES, SYMBOLS, TARGET, UNDEFINED, ancestors, blank, check,
                      closure, configs, forward, inputs, pair, read_table)

# The two-cell sweep is independent of the cheaper one-row sweep.
PAIRS = [(2, 2), (2, 4), (4, 2), (3, 3), (5, 3), (2, 3), (3, 2), (4, 3), (2, 6)]
EXCEPTIONS = {
    ("B0", "H0", "0RM", "1RA", "L", "E"),
    ("B0", "H0", "0RM", "1RA", "M", "E"),
    ("B0", "H0", "0RM", "1RA", "R", "E"),
    ("B1", "G1", "1LB", "0LK", "G", "E"),
}


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def successor(p, q):
    return (p+q, 2) if prime(p) and prime(q) else (p-1, q+1)


def output(n):
    return {-1} | set(range(1, n+1))


def obligation(p, q, cutoff):
    """Return a forced terminal sum below cutoff, or 0 for no such terminal."""
    while p+q < cutoff:
        if p == 1:
            return p+q
        p, q = successor(p, q)
    return 0


def merge(table, entry, size, limit):
    # All inputs have the same table and entry. Identical relative configurations
    # have identical futures, even after an absolute translation.
    seen = {}
    for total in range(3, size):
        for p in range(1, total-1):
            q = total-p
            label = obligation(p, q, size+4)
            for _, key, head, ones in configs(table, entry, pair(p, q), limit-1):
                c = (key[0], frozenset(i-head for i in ones))
                if c in seen:
                    if seen[c] != label:
                        return True
                    break
                seen[c] = label
    return False


def words(ones):
    """Current bit and left/right stacks, nearest neighbour first (low bit)."""
    return (int(0 in ones), sum(1 << (-i-1) for i in ones if i < 0),
            sum(1 << (i-1) for i in ones if i > 0))


def separated(table, start, source, dest, target, width, cap):
    """Prove non-reachability by closure of local windows and stack extensions.

    Each stack is infinite with a zero tail. For each side and each word of
    length width, extensions stores possible next bits anywhere on that stack.
    A previous pop is revisited if a later push discovers a new extension.
    """
    mask = (1 << width)-1
    extensions, waiting = defaultdict(set), defaultdict(set)
    bit, l, r = words(source)
    pending = [(start, bit, l & mask, r & mask)]
    for side, word in enumerate((l, r)):
        while True:
            extensions[side, word & mask].add((word >> width) & 1)
            if word == 0:
                break
            word >>= 1
    bit, l, r = words(target)
    wanted = (dest, bit, l & mask, r & mask)
    seen = set()

    def fire(key, continuation, high):
        side, block = key
        nxt, read, other = continuation
        popped = (block >> 1) | (high << (width-1))
        pending.append((nxt, read, other, popped) if side else (nxt, read, popped, other))

    while pending:
        c = pending.pop()
        if c in seen:
            continue
        if c == wanted or len(seen) >= cap:
            return False  # possible, or incomplete
        seen.add(c)
        s, bit, l, r = c
        action = table[s + str(bit)]
        if action == UNDEFINED:
            continue
        w, d, u = action
        side = int(d == "R")
        other, block = (l, r) if side else (r, l)
        pushed = ((other << 1) | int(w)) & mask
        high = other >> (width-1)
        added = (1-side, pushed)
        if high not in extensions[added]:
            extensions[added].add(high)
            for continuation in waiting[added]:
                fire(added, continuation, high)
        pop = (side, block)
        continuation = (u, block & 1, pushed)
        if continuation not in waiting[pop]:
            waiting[pop].add(continuation)
            for high in extensions[pop]:
                fire(pop, continuation, high)
    return True


def labels(table, stops, stats):
    """Reduce a candidate to a superset of possible (entry, stop) labels."""
    options = {(e, z) for z in stops
               for e in ancestors(table, z, output(3), pair(1, 2)) if e != z}
    if not options:
        stats["boundary backwards"] += 1
        return options
    for p, q in PAIRS[:5]:
        target = pair(*successor(p, q))
        options = {(e, z) for e, z in options if e in ancestors(table, e, target, pair(p, q))}
        if not options:
            stats["pairs backwards"] += 1
            return options
    for q in range(2, 7):
        keep = set()
        for e, z in options:
            kind, answer = forward(table, e, pair(1, q), 46, boot=False)
            if kind == "unknown" or (kind == "halt" and answer == (z, output(q+1))):
                keep.add((e, z))
        options = keep
        if not options:
            stats["boundary forwards"] += 1
            return options
    stats["deferred"] += 1
    return options


def deeper(table, e, z):
    for size, steps in [(8, 60), (12, 310), (17, 380)]:
        if merge(table, e, size, steps):
            return "incompatible futures"
    for width, cap in [(6, 610), (8, 2800)]:
        if any(separated(table, e, pair(1, q), z, output(q+1), width, cap)
               for q in range(2, 6)):
            return "boundary window"
        if any(separated(table, e, pair(p, q), e, pair(*successor(p, q)), width, cap)
               for p, q in PAIRS):
            return "pair window"
        if all(separated(table, s, set(), e, TARGET, width, cap) for s in STATES):
            return "boot window"
    return "Lean cases"


def enumerate_edits(base):
    for u, v in itertools.combinations(base, 2):
        if u[0] == v[0]:
            continue
        for x in SYMBOLS:
            if x == base[u]:
                continue
            for y in SYMBOLS:
                if y != base[v]:
                    yield u, v, x, y


def check_all(repo):
    base = read_table(repo)
    check([k for k in base if base[k] == UNDEFINED] == ["E0"], "expected E0 only")
    before = closure(base)
    check(all(len(t) != len(pair(1, 2)) for _, _, t in before), "unexpected ancestor")
    moves = {a for c in before for a, _ in inputs(*c)}
    tables, choices = Counter(), Counter()
    rest = set()
    for u, v, x, y in enumerate_edits(base):
        edits = {u: x, v: y}
        stops = set() if "E0" in edits else {"E"}
        if u[1] == "0" and x == UNDEFINED:
            stops.add(u[0])
        if v[1] == "0" and y == UNDEFINED:
            stops.add(v[0])
        if not stops:
            tables["no stop"] += 1
            continue
        if stops == {"E"} and x not in moves and y not in moves:
            tables["last edit"] += 1
            continue
        table = base | edits
        if all(blank(table, s)[0] in {"halt", "drift", "repeat"} for s in STATES):
            tables["blank"] += 1
            continue
        for e, z in labels(table, stops, tables):
            reason = deeper(table, e, z)
            choices[reason] += 1
            if reason == "Lean cases":
                rest.add((u, v, x, y, e, z))
    print("Distinct rows, tables:", dict(tables))
    print("Deferred labels:", dict(choices))
    print("For Exceptions.lean:", sorted(rest))
    check(sum(tables.values()) == 18*17//2 * 4 * 72**2, "incomplete enumeration")
    check(rest == EXCEPTIONS, ("unexpected residual cases", rest ^ EXCEPTIONS))
    print("All remaining labels match the two infinite families in Exceptions.lean.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="pinned goldbach-18-one-mark checkout")
    check_all(parser.parse_args().repo)
