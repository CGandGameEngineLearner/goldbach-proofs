"""Check the retained (difference,sum) pairs for a seven-point centered hexagon."""

from fractions import Fraction
from itertools import combinations, product


def permitted(a, b):
    hexagon = (-a - b, -b, -a, 0, a, b, a + b)
    rows = []
    for quad in combinations(hexagon, 4):
        signed = {k: set() for k in (0, 2)}
        for coeffs in product((-1, 0, 1), repeat=4):
            total = sum(coeffs)
            if total in signed and any(coeffs):
                signed[total].add(sum(c * v for c, v in zip(coeffs, quad)))
        if 0 not in signed[0]:
            rows.append((sum(quad), signed[2], quad))

    def classify(selected):
        if len({total for total, _, _ in selected}) < 2:
            return None
        free = set()
        forced = set()
        for z in set.union(*(s for _, s, _ in selected)):
            missing = {total for total, s, _ in selected if z not in s}
            if not missing:
                free.add(z)
            elif len(missing) == 1:
                forced.add((z, missing.pop()))
        return (free, forced)

    return rows, classify


if __name__ == "__main__":
    special = {Fraction(i, j) for i in range(1, 13) for j in range(1, i)}
    exceptional = []
    for slope in sorted(special | {Fraction(13)}):
        a, b = slope.denominator, slope.numerator
        rows, check = permitted(a, b)
        free, conditional = check(rows)
        assert free == {0}, (slope, free)
        if conditional:
            exceptional.append((str(slope), sorted(conditional)))
    print(len(special), "critical slopes plus one generic value")
    print("The additional constrained pairs (z,w) are", exceptional)
