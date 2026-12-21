"""Recheck the three public K66 tables from discussion #12876 (comment 20581452).

Save the Markdown body to a file, then run python3 symmetry.py comment.md.
Only Python 3.9+ and its standard library are required. No network access.
"""
import hashlib
import itertools
import json
import math
import re
import sys
from collections import Counter
from pathlib import Path

N = 66
V = range(N)
I = range(N - 1)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def table(block):
    raw = re.search(r"```text\s+(.*?)\s*```", block, re.S)
    require(raw, "missing table")
    rows = []
    for line in raw.group(1).splitlines():
        row = [-1] * N
        for item in line.split():
            require(re.fullmatch(r"[0-9]{4}", item), "invalid edge")
            a, b = divmod(int(item), 100)
            require(a < b < N and row[a] == row[b] == -1, "bad endpoints")
            row[a], row[b] = b, a
        require(-1 not in row, "incomplete matching")
        rows.append(row)
    data = json.dumps(rows, separators=(",", ":")) + "\n"
    digest = hashlib.sha256(data.encode("ascii")).hexdigest()
    require(digest in block, "table digest mismatch")
    return rows


def alternating(a, b):
    v = 0
    tour = []
    for _ in range(N // 2):
        tour.extend((v, a[v]))
        v = b[a[v]]
    require(v == 0 and sorted(tour) == list(V), "non-Hamiltonian pair")
    return tour


def order(p):
    visited = set()
    result = 1
    for x in V:
        if x in visited:
            continue
        y = x
        length = 0
        while y not in visited:
            visited.add(y)
            length += 1
            y = p[y]
        require(y == x, "not a permutation")
        result = math.lcm(result, length)
    return result


def audit(rows):
    require(len(rows) == N - 1, "row count")
    color = [[-1] * N for _ in V]
    for i, row in enumerate(rows):
        require(len(row) == N, "row length")
        for x, y in enumerate(row):
            require(0 <= y < N and y != x and row[y] == x, "invalid matching")
            require(color[x][y] == -1, "edge repeated")
            color[x][y] = i
    require(all(color[x].count(-1) == 1 for x in V), "edge omitted")

    # Fix rows 0 and 1 and an orientation of their alternating cycle.
    # Its image is determined by an unordered target pair, the starting
    # vertex and a direction. Both directions are needed for each start.
    source = alternating(rows[0], rows[1])
    hist = Counter()
    examined = 0
    for i, j in itertools.combinations(I, 2):
        target = alternating(rows[i], rows[j])
        for sequence in (target, target[::-1]):
            for k in V:
                examined += 1
                p = [0] * N
                for x, y in zip(source, sequence[k:] + sequence[:k]):
                    p[x] = y
                # The image of the edge at 0 gives the only possible
                # target color. Check the entire image of every row.
                for row in rows:
                    other = rows[color[p[0]][p[row[0]]]]
                    if any(p[row[x]] != other[p[x]] for x in V):
                        break
                else:
                    hist[order(p)] += 1
    require(examined == 274560, "candidate count")
    require(hist[1] == 1, "identity")
    return dict(sorted(hist.items()))


def main(path):
    text = Path(path).read_text(encoding="utf-8")
    for name in ("Q31", "Q48", "Q64"):
        blocks = [b.split("</details>")[0] for b in text.split("<details>")[1:]
                  if name in b.split("</summary>")[0]]
        require(len(blocks) == 1, f"expected one table for {name}")
        hist = audit(table(blocks[0]))
        print(name, "group size", sum(hist.values()), "element orders", hist, flush=True)


if __name__ == "__main__":
    main(sys.argv[1])
