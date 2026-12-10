"""Generate rational line-cover certificates; SciPy is used for discovery only."""
import itertools
import json
import math
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

PRIME = 41
DENOMINATOR = 10000


def build_model(a, b):
    points = sorted((x, level * pow(x, -1, PRIME) % PRIME)
                    for level in (a, b) for x in range(1, PRIME))
    incidences = defaultdict(set)
    for (i, (x, y)), (j, (u, v)) in itertools.combinations(enumerate(points), 2):
        dx, dy = u - x, v - y
        divisor = math.gcd(dx, dy)
        dx, dy = dx // divisor, dy // divisor
        incidences[dx, dy, dx * y - dy * x].update((i, j))
    lines = sorted(tuple(sorted(ids)) for ids in incidences.values() if len(ids) >= 3)
    return points, lines


def cover(lines, point_count):
    incidence = np.zeros((point_count, len(lines)))
    for j, ids in enumerate(lines):
        incidence[list(ids), j] = 1
    excess = np.array([len(ids) - 2 for ids in lines])
    result = linprog(-excess, A_ub=incidence, b_ub=np.ones(point_count),
                     bounds=(0, None), method='highs')
    if not result.success:
        raise RuntimeError(result.message)
    weights = np.floor(np.maximum(0, result.x) * DENOMINATOR).astype(int)
    # Round conservatively; all correctness checks are performed by verify.py.
    return [[ids[0], ids[1], int(w)] for ids, w in zip(lines, weights) if w > 0]


def trim(lines, point_count):
    remaining = set(range(point_count))
    overloaded = [set(ids) for ids in lines]
    while overloaded:
        counts = Counter(i for ids in overloaded for i in ids)
        choice = min(counts, key=lambda i: (-counts[i], i))
        remaining.remove(choice)
        for ids in overloaded:
            ids.discard(choice)
        overloaded = [ids for ids in overloaded if len(ids) >= 3]
    return sorted(remaining)


def main():
    cert = {'prime': PRIME, 'denominator': DENOMINATOR, 'pairs': {}, 'witness': {}}
    best = 0
    for a, b in itertools.combinations(range(1, PRIME), 2):
        if (a, b) > (PRIME - b, PRIME - a):
            continue
        points, lines = build_model(a, b)
        cert['pairs'][f'{a},{b}'] = cover(lines, len(points))
        chosen = trim(lines, len(points))
        if len(chosen) > best:
            cert['witness'] = {'levels': [a, b], 'points': [points[i] for i in chosen]}
            best = len(chosen)
    path = Path(__file__).with_name('p41-certificate.json')
    path.write_text(json.dumps(cert, separators=(',', ':')) + '\n', encoding='utf8')
    print(f"Generated {len(cert['pairs'])} line covers; witness size {best}.")


if __name__ == '__main__':
    main()
