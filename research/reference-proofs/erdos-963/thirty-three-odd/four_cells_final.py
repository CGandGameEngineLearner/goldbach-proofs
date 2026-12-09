"""Enumerate the four integer cell sizes; no point sets are searched."""

from itertools import product


full = {8: 12, 9: 7, 10: 6, 11: 2, 12: 1, 13: 0}
partial = {12: 3, 13: 0}
maxima = []
candidates = []
for minimum in range(1, 8):
    valid = []
    for rest in product(range(minimum, 14), repeat=3):
        cells = (minimum, *rest)
        for i, size in enumerate(cells):
            opposite = cells[(i + 2) % 4]
            cap = full.get(size, 13) if opposite >= 6 else (
                partial.get(size, 13) if opposite >= 2 else 13)
            if cells[(i + 1) % 4] > cap:
                break
        else:
            valid.append(cells)
    maxima.append(max(map(sum, valid)))
    candidates.extend(cells for cells in valid if sum(cells) >= 34)

assert set(candidates) == {(5, 8, 11, 10)}
print("Maximum totals at minima 1 through 7:", *maxima)
print("Patterns requiring the eight-before-eleven argument:", *candidates)
