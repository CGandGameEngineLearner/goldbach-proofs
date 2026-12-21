"""Check meeting constraints on finite orbit prefixes. See OrbitInputs.lean."""
import argparse
from pathlib import Path

from one_edit import STATES, check, configs, pair, read_table
from ports import parse
from two_edit import prime, words


def blocked(p, q, n):
    """Intersection.block with the initial left bound and then full rounds."""
    if n < p+q or n % 2 != (p+q) % 2:
        return False
    limit = p if n == p+q else n-2
    return not any(prime(j) and prime(n-j) for j in range(2, limit+1))


def compatible(x, y):
    return sum(x) % 2 == sum(y) % 2 and all(
        blocked(*x, n) == blocked(*y, n) for n in range(3, max(sum(x), sum(y))+1))


def conflict(table, entry, max_sum, steps):
    """Return an observed violation of a necessary condition or None.

    No inference is drawn from two prefixes failing to meet. The dictionary
    keys encode complete head-relative configurations, including both tails.
    """
    seen, offsets = {}, {}
    for total in range(3, max_sum+1):
        for p in range(1, total-1):
            y = (p, total-p)
            for j, key, head, ones in configs(table, entry, pair(*y), steps):
                c = (key[0], *words({u-head for u in ones}))
                x, i = seen.setdefault(c, (y, j))
                if x == y and i == j:
                    continue
                if (x, y) not in offsets:
                    if not compatible(x, y):
                        return "incompatible sums or blocks", x, y, (i, j)
                    offsets[x, y] = (0, 0) if x == y else (i, j)
                k, l = offsets[x, y]
                if i+l != j+k:
                    return "incompatible times", x, y, (k, l), (i, j)
    return None


def self_test(mark_repo):
    t = read_table(mark_repo)
    check(not compatible((1, 4), (2, 3)), "sum five must split")
    check(compatible((2, 3), (5, 2)), "second pair follows the first")
    check(not compatible((2, 2), (2, 3)), "parities differ")
    check(conflict(t, "O", 14, 300) is None, "unexpected rejection of the R table")
    loop = t | {"O1": "1RP", "P1": "1LO"}
    check(conflict(loop, "O", 3, 2) == (
        "incompatible times", (1, 2), (1, 2), (0, 0), (0, 2)), "missed cycle")
    print("Orbit examples, R table and synthetic cycle checked.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--table", type=Path, help="18 words in A..R order, see ports.py")
    group.add_argument("--mark-repo", type=Path, help="pinned one-mark repository")
    ap.add_argument("--entry", choices=STATES, default="O")
    ap.add_argument("--max-sum", type=int, default=14)
    ap.add_argument("--steps", type=int, default=300, help="prefix length per starting pair")
    args = ap.parse_args()
    if args.max_sum < 3 or args.steps < 0:
        ap.error("expected --max-sum >= 3 and --steps >= 0")
    if args.mark_repo:
        self_test(args.mark_repo)
        table = read_table(args.mark_repo)
    else:
        table = parse(args.table.read_text(encoding="utf-8"))
    result = conflict(table, args.entry, args.max_sum, args.steps)
    print(result or "No contradiction on these finite prefixes. This is not a certificate.")
