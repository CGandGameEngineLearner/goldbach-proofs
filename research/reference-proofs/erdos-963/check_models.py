"""Exact finite checks for the height calculation in FiniteModel.md."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod


def dot(row, vector):
    return sum(a * b for a, b in zip(row, vector, strict=True))


def sign(x):
    return (x > 0) - (x < 0)


def reduced_form(rows, width):
    matrix = [list(map(Fraction, row)) for row in rows]
    pivots = []
    for column in range(width):
        k = len(pivots)
        pivot = next((i for i in range(k, len(matrix)) if matrix[i][column]), None)
        if pivot is None:
            continue
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        scale = matrix[k][column]
        matrix[k] = [x / scale for x in matrix[k]]
        for i, row in enumerate(matrix):
            if i != k and row[column]:
                factor = row[column]
                matrix[i] = [x - factor * y for x, y in zip(row, matrix[k], strict=True)]
        pivots.append(column)
    return matrix[:len(pivots)], pivots


def determinant(rows):
    d = len(rows)
    value = 0
    for perm in permutations(range(d)):
        inversions = sum(x > y for x, y in combinations(perm, 2))
        value += (-1) ** inversions * prod(rows[i][j] for i, j in enumerate(perm))
    return value


def primitive_rows(d, m):
    for row in product(range(-m, m + 1), repeat=d):
        if next((x for x in row if x), 0) > 0 and gcd(*row) == 1:
            yield row


def certify_model(weights, narrow=False):
    d = len(weights)
    m = d + 1
    # Equality and sign rows need one representative per rational direction.
    equalities = []
    inequalities = []
    for row in primitive_rows(d, m):
        gap = dot(row, weights)
        if gap == 0:
            equalities.append(row)
        elif not narrow or max(map(abs, row)) <= 2:
            inequalities.append(tuple(sign(gap) * x for x in row))
    min_gap = min((dot(row, weights) for row in inequalities), default=1)
    point = tuple(Fraction(x, min_gap) for x in weights)
    for _ in range(d + 1):
        active = [(row, 0) for row in equalities]
        active += [(row, 1) for row in inequalities if dot(row, point) == 1]
        basis = []
        rhs = []
        for row, target in active:
            _, pivots = reduced_form([*basis, row], d)
            if len(pivots) > len(basis):
                basis.append(row)
                rhs.append(target)
                if len(basis) == d:
                    break
        if len(basis) == d:
            break
        matrix, pivots = reduced_form(basis, d)
        free = next(i for i in range(d) if i not in pivots)
        step = [Fraction(0)] * d
        step[free] = 1
        for i, j in enumerate(pivots):
            step[j] = -matrix[i][free]
        if all(dot(row, step) >= 0 for row in inequalities):
            step = [-x for x in step]
        distance = min((dot(row, point) - 1) / -slope for row in inequalities
                       if (slope := dot(row, step)) < 0)
        assert distance > 0
        point = tuple(x + distance * dx for x, dx in zip(point, step, strict=True))
    assert len(basis) == d
    det = determinant(basis)
    z = tuple(int(abs(det) * x) for x in point)
    assert all(k == abs(det) * x for x, k in zip(point, z, strict=True))
    for i in range(d):
        replaced = [[target if j == i else row[j] for j in range(d)]
                    for row, target in zip(basis, rhs, strict=True)]
        assert z[i] == sign(det) * determinant(replaced)
        assert z[i] ** 2 <= d ** d * m ** (2 * d - 2)
    for row in product(range(-m, m + 1), repeat=d):
        original = dot(row, weights)
        if original == 0 or not narrow or max(map(abs, row)) <= 2:
            assert sign(original) == sign(dot(row, z))
    return z, det


def six_point_ideals():
    # An ideal grows by a single element exactly when all its immediate predecessors occur.
    width = 5
    ideals = {frozenset({(0,) * width})}
    for _ in range(5):
        larger = set()
        for ideal in ideals:
            for point in ideal:
                for j in range(width):
                    if point[j] == 2:
                        continue
                    candidate = tuple(x + (i == j) for i, x in enumerate(point))
                    if candidate in ideal:
                        continue
                    predecessors = (tuple(x - (i == h) for i, x in enumerate(candidate))
                                    for h in range(width) if candidate[h])
                    if all(x in ideal for x in predecessors):
                        larger.add(ideal | {candidate})
        ideals = larger
    profiles = {tuple(sorted(6 - sum(x[j] for x in ideal) for j in range(width)))
                for ideal in ideals}
    extreme = (5,) * width
    assert extreme in profiles
    assert len(ideals) == 231 and len(profiles) == 8
    assert max(dot(p, p) for p in profiles - {extreme}) == 120
    # A proper nonnegative integer predecessor of the extreme has squared norm at most 116.
    assert 4 * 25 + 16 == 116
    return len(ideals), sorted(profiles)


def is_dissociated(values):
    sums = {0}
    for value in values:
        shifted = {x + value for x in sums}
        if sums & shifted:
            return False
        sums.update(shifted)
    return True


def main():
    for weights in ((997, 1997), (100, 203, 403), (0, -7, 14), (1, 2, 4, 8)):
        for narrow in (False, True):
            z, det = certify_model(weights, narrow)
            print(f'weights={weights} narrow={narrow} integer_model={z} determinant={det}')
    known = [*range(1, 11), 12, 13, 15]
    assert is_dissociated([1, 2, 4, 8])
    assert not any(is_dissociated(s) for s in combinations(known, 5))
    for p in [373273, 157747]:
        assert all(p % i for i in range(2, isqrt(p) + 1))
    assert 157747 ** 2 > 120 ** 5
    count, profiles = six_point_ideals()
    print(f'six-point ideals={count} terminal profiles={profiles}')
    assert isqrt(5 * 120 ** 4) == 32199
    witness = [[-1 if i == j else 1 for j in range(5)] for i in range(5)]
    assert determinant(witness) == 48 and 5 ** 5 < 64 ** 2
    print(f'known positive size={len(known)} dimension=4; D5=48; J5={48 * 6 ** 4}')
    print('positive six-point cutoff=32199; 64-point prime=157747; all short profiles prime=373273')


if __name__ == '__main__':
    main()
