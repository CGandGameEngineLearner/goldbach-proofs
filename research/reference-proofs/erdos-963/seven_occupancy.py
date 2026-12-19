"""Check the four nonempty residue sizes in the seven-element deduction."""

from itertools import product


transition = {9: 11, 10: 10, 11: 8, 12: 4, 13: 2}
maxima = []
maximizers = []
for smallest in range(1, 8):
    accepted = []
    for others in product(range(smallest, 14), repeat=3):
        cells = (smallest, *others)
        if all(cells[(i + 2) % 4] < 6 or
               cells[(i + 1) % 4] <= transition.get(size, 13)
               for i, size in enumerate(cells)):
            accepted.append(cells)
    maximum = max(map(sum, accepted))
    maxima.append(maximum)
    maximizers.extend(cells for cells in accepted if sum(cells) == 37)

print("Maximum total for smallest cell 1 through 7:", *maxima)
print("Maximizers:", *maximizers)
assert max(maxima) == 37
