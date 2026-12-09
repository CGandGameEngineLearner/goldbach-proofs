"""Exact sorted gap spaces for six labels without an affinely dissociated five-set."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd


def primitive(row):
    g = 0
    for x in row:
        g = gcd(g, x)
    return tuple(x // g for x in row) if g else tuple(row)


def positive_possible(forms):
    """Fourier elimination for the homogeneous strict inequalities f(t)>0."""
    forms = set(map(primitive, forms))
    while forms:
        if any(not any(r) for r in forms):
            return False
        plus = [r for r in forms if r[-1] > 0]
        minus = [r for r in forms if r[-1] < 0]
        reduced = {r[:-1] for r in forms if r[-1] == 0}
        for p in plus:
            for n in minus:
                reduced.add(primitive(tuple(-n[-1]*x+p[-1]*y for x, y in zip(p[:-1], n[:-1]))))
        forms = reduced
    return True


def gap_forms(equations):
    """Rational nullspace coordinates, scaled by a common positive denominator."""
    from math import lcm

    rows = [list(map(Fraction, row)) for row in equations]
    pivots = []
    dim = len(rows[0])
    for j in range(dim):
        k = len(pivots)
        pivot = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        d = rows[k][j]
        rows[k] = [x/d for x in rows[k]]
        for i, r in enumerate(rows):
            if i != k and r[j]:
                a = r[j]
                rows[i] = [x-a*y for x, y in zip(r, rows[k])]
        pivots.append(j)
    free = [j for j in range(dim) if j not in pivots]
    result = []
    for j in range(dim):
        if j in free:
            result.append(tuple(Fraction(int(k == j)) for k in free))
        else:
            result.append(tuple(-rows[pivots.index(j)][k] for k in free))
    factor = lcm(*(x.denominator for row in result for x in row))
    return tuple(tuple(int(x*factor) for x in row) for row in result)


def covers():
    """A missing pair is an edge if its complementary quad is a parallelogram."""
    labels = range(6)
    edges = list(combinations(labels, 2))
    for size in range(3, 6):
        for candidate in combinations(edges, size):
            degrees = Counter(i for pair in candidate for i in pair)
            if len(degrees) == 6 and all(min(degrees[i], degrees[j]) == 1 for i, j in candidate):
                yield candidate


def templates(size=6):
    labels = range(size)
    spaces = set()
    omitted = covers() if size == 6 else (((i,),) for i in labels)
    for cover in omitted:
        equations = []
        for pair in cover:
            i, j, k, l = [s for s in labels if s not in pair]
            equations.append([int(i <= h < j)-int(k <= h < l) for h in range(size-1)])
        space = gap_forms(equations)
        if positive_possible(space):
            spaces.add(space)
    return sorted(spaces)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def unsigned(row):
    row = primitive(row)
    first = next((n for n in row if n), 1)
    return row if first > 0 else tuple(-x for x in row)


def quad_forms(gaps):
    x = [(0,)*len(gaps[0])]
    for g in gaps:
        x.append(add(x[-1], g))
    quads = []
    for a, b, c, d in combinations(x, 4):
        F = a, b, c, d
        t = add(add(a, b), add(c, d))
        eq = sub(add(a, d), add(b, c))
        opts = {sub(sub(t, u), v) for u, v in combinations_with_replacement(F, 2)}
        triples = {sub(t, u) for u in F}
        quads.append((eq, t, opts, triples))
    return quads


def spectrum(quads, key, zero):
    family = [(key(t), {key(v) for v in D}, {key(v) for v in triples})
              for eq, t, D, triples in quads if key(eq) != zero]
    assert len({t for t, _, _ in family}) >= 2
    candidates = set.union(*(D for _, D, _ in family))
    lost = [len({t for t, D, _ in family if v not in D}) for v in candidates]
    K = set.intersection(*(triples for _, _, triples in family))
    return len(K), lost.count(0), lost.count(1)


def geometry(gaps):
    q = quad_forms(gaps)
    zero = (0,)*len(gaps[0])
    values = {v for _, _, D, _ in q for v in D}
    totals = {t for _, t, _, _ in q}
    triples = {v for _, _, _, T in q for v in T}
    walls = {unsigned(sub(a, b)) for X in (values, totals, triples) for a, b in combinations(X, 2)}
    walls.update(unsigned(eq) for eq, _, _, _ in q)
    walls.discard(zero)
    def profile(key, zero):
        record = spectrum(q, key, zero)
        if len(gaps) == 4 and record == (3, 7, 2):
            assert len({key(g) for g in gaps}) == 1
        return record
    results = [profile(lambda v: v, zero)]
    if len(zero) == 1:
        return results, (0,0)
    planes = []
    for h in walls:
        j = next(j for j, c in enumerate(h) if c)
        project = lambda v: tuple(h[j]*v[k]-v[j]*h[k] for k in range(3) if k != j)
        if positive_possible(project(g) for g in gaps):
            planes.append(h)
            results.append(profile(project, (0, 0)))
    lines = set()
    for (a,b,c),(d,e,f) in combinations(planes, 2):
        v = unsigned((b*f-c*e,c*d-a*f,a*e-b*d))
        assert any(v)
        lines.add(v)
    positive_lines = 0
    for v in lines:
        dot = lambda form: sum(x*y for x,y in zip(form,v))
        vals = [dot(g) for g in gaps]
        if min(vals) > 0 or max(vals) < 0:
            positive_lines += 1
            results.append(profile(dot, 0))
    return results, (len(planes), positive_lines)


if __name__ == "__main__":
    print("minimal covers", sum(1 for _ in covers()))
    for size in (5, 6):
        spaces = templates(size)
        print("labels", size, "positive gap spaces", Counter(len(f[0]) for f in spaces))
        all_profiles = []
        for i, f in enumerate(spaces):
            profiles, counts = geometry(f)
            all_profiles.extend(profiles)
            print(i+1, len(f[0]), *counts, max(a+b for _,a,b in profiles))
        if size == 5:
            assert set(all_profiles) == {
                (1,5,0), (1,5,1), (1,5,2), (2,7,0), (2,7,1), (3,7,2)
            }
            # The exceptional y coordinates for this arithmetic progression are
            # its previous and next terms, which cannot lie in the opposite fiber.
            all_profiles = [(k, a, 0 if (k,a,b) == (3,7,2) else b) for k,a,b in all_profiles]
        for v in range(1, 8):
            bounds = [k+max(0, min(a+b-v+1, a+b//v)) for k,a,b in all_profiles]
            print("other size", v, "combined upper", max(bounds))
