"""Exact, tiny sanity checks for the reading notes. Python 3.10+, no I/O beyond stdout."""
from collections import Counter


def step(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def path(x, steps):
    values = [x]
    for _ in range(steps):
        values.append(step(values[-1]))
    return values


def verify(flag, message):
    if not flag:
        raise ValueError(message)
    print(message)


def clocks_and_peak():
    ordinary = [5]
    while len(ordinary) < 6:
        x = ordinary[-1]
        ordinary.append(x // 2 if x % 2 == 0 else 3 * x + 1)
    fast = path(5, 4)
    odds = [x for x in fast if x % 2]
    verify(ordinary == [5, 16, 8, 4, 2, 1] and fast == [5, 8, 4, 2, 1] and odds == [5, 1],
           "spine   5 to 1 takes 5 ordinary, 4 shortcut, 1 odd step")
    twice = path(1, 4)
    a = next(i for i in range(1, len(twice)) if twice[i] == twice[0])
    k = sum(x % 2 for x in twice[:a])
    peak = max(twice[:a])
    verify((a, k, peak) == (2, 1, 2) and sum(x % 2 for x in twice[:-1]) == 2,
           "peak    1,2,1 has least period 2 and odd count 1, even after another lap")


def hit(x, target):
    seen = set()
    for _ in range(100):
        if x == target:
            return True
        if x in seen:
            return False
        seen.add(x)
        x = step(x)
    raise ValueError("No hit or repeat within the test budget")


def grid():
    cells = [[hit(x, 5) for x in (a, a + 1)] for a in (14, 16, 18)]
    counts = (sum(map(any, cells)), sum(map(all, cells)), sum(map(sum, cells)))
    verify(counts == (3, 2, 5), "basin   X=13, target 5, occupied/full/hits = 3/2/5")


def words():
    records = {x: path(x, 3) for x in range(8, 16)}
    codes = {x: tuple(i for i, y in enumerate(v[:-1]) if y % 2) for x, v in records.items()}
    verify(len(set(codes.values())) == 8 and Counter(map(len, codes.values())) == {0: 1, 1: 3, 2: 3, 3: 1},
           "escape  eight parity words of length 3, with layer sizes 1,3,3,1")
    matches = [x for x, ys in records.items() if ys[-1] == 17]
    verify(matches == [14] and records[14] == [14, 7, 11, 17] and codes[14] == (1, 2),
           "return  only 14 reaches 17 at step 3 in [8,16). Return membership is a separate test.")


def arcs():
    points = [7]
    word = []
    for _ in range(5):
        y = 3 * points[-1] + 1
        a = 0
        while y % 2 == 0:
            a += 1
            y //= 2
        points.append(y)
        word.append(a)
    verify(points == [7, 11, 17, 13, 5, 1] and word == [1, 1, 2, 3, 4],
           "arc     edge valuations 1,1,2,3,4. The last vertex has no recorded outgoing edge.")
    d = 25
    q = [4 * 8**(d - i) * 9**i - 5 for i in range(d + 1)]
    for a, z in zip(q, q[1:]):
        p = (3 * a + 1) // 2
        if not (a % 4 == z % 4 == 3 and p % 8 == 1 and a < z < p
                and 2 * p == 3 * a + 1 and 4 * z == 3 * p + 1):
            raise ValueError("invalid run")
    # Each complete run contributes slope 9/8 > 1. The window does not close.
    verify(q[0] >= 2**74 and 4**(d - 1) * q[0] < 37**(d - 1)
           and 5**(d - 1) * q[0] >= 26**(d - 1),
           "arc     depth 25 defeats base 37/4, not the proposed base 26/5")


if __name__ == "__main__":
    clocks_and_peak()
    grid()
    words()
    arcs()
