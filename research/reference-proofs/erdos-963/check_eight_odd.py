"""Prove eight positive odd integers contain five with distinct subset sums.

Run with Python 3.10+. The finite search uses only exact integer arithmetic.
"""
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd


def relations(quadruple):
    first, second, third, last = quadruple
    rows = []
    for coefficients in [(1, -1, -1, 1), (1, 1, 1, -1)]:
        row = [0] * 8
        for i, c in zip((first, second, third, last), coefficients):
            row[i] = c
        rows.append(tuple(row))
    return rows


def inconsistent_odd(rows):
    # Substitute x_i=2y_i+1. Each row has even coefficient sum.
    matrix = [list(row) + [-sum(row)//2] for row in rows]
    while matrix:
        reduced = []
        for row in matrix:
            divisor = reduce(gcd, row[:-1], 0)
            if divisor == 0:
                if row[-1] != 0:
                    return True
            elif row[-1] % divisor:
                return True
            else:
                reduced.append([v//divisor for v in row])
        if not reduced:
            break
        pivot = min(reduced, key=lambda r: sum(bool(x) for x in r[:-1]))
        col = min((i for i, x in enumerate(pivot[:-1]) if x), key=lambda i: abs(pivot[i]))
        reduced.remove(pivot)
        matrix = [[pivot[col]*x-row[col]*y for x,y in zip(row,pivot)] for row in reduced]
    return False


def support(v):
    return sum(1 << i for i, a in enumerate(v) if a)


@lru_cache(maxsize=32000)
def clip(rays, row):
    # With x_-1=0, use the positive variables x_i - x_(i-1).
    gap_row = tuple(sum(row[i:]) for i in range(8))
    pairs = [(v, sum(x*y for x,y in zip(v,gap_row))) for v in rays]
    if all(a == 0 for _,a in pairs):
        return rays
    candidates = {v for v,a in pairs if a == 0}
    for v, a in pairs:
        if a > 0:
            for w, b in pairs:
                if b < 0:
                    vec = tuple(a*y-b*x for x,y in zip(v,w))
                    divisor = reduce(gcd,vec)
                    candidates.add(tuple(x//divisor for x in vec))
    minimal, masks = [], []
    for v in sorted(candidates, key=lambda v: (support(v).bit_count(),v)):
        mask = support(v)
        if not any(m & mask == m for m in masks):
            masks.append(mask)
            minimal.append(v)
    if reduce(int.__or__,masks,0) != 255:
        return ()
    return tuple(sorted(minimal))


def check():
    for five in combinations(range(1,14,2),5):
        sums = {sum(subset) for size in range(6) for subset in combinations(five,size)}
        if len(sums) == 32:
            raise ArithmeticError("The seven-point example contained a dissociated five-set")
    positive = [1,2,3,4,5,6,7,8,9,10,12,13,15]
    for five in combinations(positive,5):
        sums = {sum(subset) for size in range(6) for subset in combinations(five,size)}
        if len(sums) == 32:
            raise ArithmeticError("A five-set in the thirteen-point example was dissociated")
    clauses = [tuple(row for quad in combinations(five,4) for row in relations(quad))
               for five in combinations(range(8),5)]
    counts = dict(splits=0, order=0, parity=0)

    def visit(rays, rows):
        if not rays:
            counts["order"] += 1
            return
        if inconsistent_odd(rows):
            counts["parity"] += 1
            return
        best = None
        for i, clause in enumerate(clauses):
            children = tuple(clip(rays,row) for row in clause)
            if rays in children:
                continue
            rank = (sum(bool(s) for s in children), sum(map(len, children)), i)
            if best is None or rank < best[0]:
                best = (rank, clause, children)
        if best is None:
            raise ArithmeticError("An integer feasibility obstruction is missing")
        counts["splits"] += 1
        for row, child in zip(best[1],best[2]):
            visit(child,rows+(row,))

    visit(tuple(tuple(int(i == j) for i in range(8)) for j in range(8)), ())
    print("No positive odd counterexample.", counts)


if __name__ == "__main__":
    check()
