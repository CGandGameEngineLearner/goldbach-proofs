"""Independently check the small finite lists in the seventeen-odd proof."""

from itertools import combinations, product


def canonical_rotation(pattern):
    return min(pattern[i:] + pattern[:i] for i in range(4))


def allowed_here(a, b, c, d):
    if a + c > 13 or ((c or d >= 2) and a > 7) or (d and a > 8):
        return False
    if a >= 5 and c and b > 4:
        return False
    return not (a >= 5 and c >= 2 and b > {5: 3, 6: 2}.get(a, 0))


def balanced_gaps(quad):
    sums = set()
    for coef in product((-1, 0, 1), repeat=4):
        if not sum(coef) and any(coef):
            value = sum(c * x for c, x in zip(coef, quad))
            assert value != 0, (quad, coef)
            sums.add(abs(value))
    return sums


def triple_gap(triple):
    return {abs(x - y) for x, y in combinations(triple, 2)}


def possible_shifts(first, second):
    assert triple_gap(first).isdisjoint(triple_gap(second))
    net_one = {
        sum(c * x for c, x in zip(coef, second))
        for coef in product((-1, 0, 1), repeat=3) if sum(coef) == 1
    }
    return {sum(first) - n for n in net_one}


def main():
    patterns = set()
    for a, b, c in product(range(14), repeat=3):
        d = 17 - a - b - c
        if d < 0 or d > 13:
            continue
        z = (a, b, c, d)
        if all(allowed_here(*(z[i:] + z[:i])) for i in range(4)):
            patterns.add(canonical_rotation(z))
    expected = {(0, 0, a, 17-a) for a in range(10, 14)}
    expected.update({(0, 3, 7, 7), (0, 4, 6, 7), (0, 4, 7, 6)})
    assert patterns == expected, patterns
    print("17-point occupancy profiles up to cyclic rotation:", sorted(patterns))

    split_cases = set()
    cap = {5: 3, 6: 2, 7: 0}
    for a in range(10, 14):
        b = 17-a
        for x in range((a+1)//2, 8):
            y = a-x
            if y < 5 or b <= cap[x] + cap[y]:
                split_cases.add((x, y, b))
    assert split_cases == {(7, 4, 6), (6, 4, 7), (7, 3, 7)}, split_cases
    print("Two adjacent classes, possible split (x, y, b):", sorted(split_cases))

    witnesses = [
        ((0,2,6),-3,(-3,-1,0,6),5), ((0,2,6),-1,(-1,0,1,6),3),
        ((0,2,6),1,(0,1,2,7),3), ((0,2,6),3,(0,2,3,9),5),
        ((0,4,6),-1,(-1,0,3,6),5), ((0,4,6),1,(0,1,2,7),3),
        ((0,4,6),3,(0,2,3,9),5),
    ]
    for shape, shift, quad, gap in witnesses:
        assert set(quad) <= {0, 2, 6} | {shift+x for x in shape}
        assert gap not in balanced_gaps(quad)
    reverse = [possible_shifts((0,1,2),(-3,0,3)), possible_shifts((3,4,6),(-3,2,6))]
    assert set.intersection(*reverse) == set()
    print("Seven quad witnesses checked. Last reverse shifts:", [sorted(x) for x in reverse])

    forward = [possible_shifts(i,j) for i,j in [((0,1,2),(0,3,6)),((3,4,5),(0,3,6)),
               ((0,2,4),(0,1,6)),((1,3,5),(0,1,6))]]
    assert set.intersection(*forward) == set()
    print("Four forward shift sets:", [sorted(x) for x in forward])


if __name__ == "__main__":
    main()
