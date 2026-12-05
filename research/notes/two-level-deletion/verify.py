"""Verify the p=41 certificate with exact integer arithmetic and no dependencies."""
import itertools
import json
from pathlib import Path


def determinant(u, v, w):
    return (v[0] - u[0]) * (w[1] - u[1]) - (v[1] - u[1]) * (w[0] - u[0])


def grid(a, b):
    return [(x, y) for x in range(1, 41) for y in range(1, 41)
            if (x * y) % 41 in (a, b)]


def check_cover(points, rows, denominator):
    loads = [0] * len(points)
    numerator = 0
    for i, j, weight in rows:
        assert all(type(t) is int for t in (i, j, weight))
        assert 0 <= i < j < len(points) and weight > 0
        hits = [k for k, point in enumerate(points)
                if determinant(points[i], points[j], point) == 0]
        assert len(hits) in (3, 4)
        numerator += weight * (len(hits) - 2)
        for k in hits:
            loads[k] += weight
    assert max(loads) <= denominator
    required_deletions = (numerator + denominator - 1) // denominator
    return len(points) - required_deletions


def main():
    if not __debug__:
        raise RuntimeError('Run without -O so that certificate assertions are checked.')
    cert = json.loads(Path(__file__).with_name('p41-certificate.json').read_text(encoding='utf8'))
    denominator = cert['denominator']
    assert cert['prime'] == 41 and type(denominator) is int and denominator > 0
    pairs = list(itertools.combinations(range(1, 41), 2))

    def representative(a, b):
        return min((a, b), (41 - b, 41 - a))

    representatives = {representative(a, b) for a, b in pairs}
    assert len(pairs) == 780 and len(representatives) == 400
    assert set(cert['pairs']) == {f'{a},{b}' for a, b in representatives}
    upper = {}
    for a, b in representatives:
        points = grid(a, b)
        assert len(points) == 80
        upper[a, b] = check_cover(points, cert['pairs'][f'{a},{b}'], denominator)
    family_upper = max(upper.values())
    assert family_upper == 64
    witness = cert['witness']
    a, b = witness['levels']
    chosen = {tuple(point) for point in witness['points']}
    assert (a, b) in representatives and chosen.issubset(grid(a, b))
    assert len(chosen) == len(witness['points']) == family_upper
    assert all(determinant(*triple) != 0 for triple in itertools.combinations(chosen, 3))

    maximizers = [pair for pair in pairs if upper[representative(*pair)] == family_upper]
    assert set(maximizers) == {(a, b), (41 - b, 41 - a)}
    others = [upper[representative(*pair)] for pair in pairs if pair not in maximizers]
    assert len(others) == 778 and max(others) <= 60
    print(f'Checked {len(representatives)} exact line covers for all {len(pairs)} level pairs.')
    print(f'Exact maximum {family_upper}, attained only by {maximizers}.')
    print(f'Upper bound for the other {len(others)} pairs: {max(others)}.')
    print(f'Lower witness comprises {len(chosen)} distinct grid points for ({a}, {b}).')


if __name__ == '__main__':
    main()
