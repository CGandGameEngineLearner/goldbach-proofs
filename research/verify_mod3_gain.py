"""Exact verification of the mod-3 gain constants behind the distinct five-power kernel.

Two constants are checked here, both with exact rational arithmetic (no floating point
is used for any comparison):

1. The uniform mod-3 density of five-element subsets of ``[1, L]``.

   ``2^j mod 3`` depends only on the parity of ``j``, so the power sum of a five-element
   subset modulo three is determined by how many of its exponents are odd.  The three
   residue classes therefore have closed forms, and clearing denominators yields seven
   factorised identities (``16A - C(2h,5)``, ``39A - 10C(2h,5)``, ``32B - 11C(2h,5)``
   for even windows; ``16A - C(2h+1,5)``, ``39A - 10C(2h+1,5)``, ``32B - 11C(2h+1,5)``,
   ``32C - 11C(2h+1,5)`` for odd windows).  ``Conjectures.Goldbach.RedTeamBMod3Kernel``
   proves them; the module also proves that every residue class holds at least
   ``10/39`` of the five-element subsets once ``L >= 15``, and that the density of
   class zero has ``5/16`` as its supremum, never attained at finite ``L``.

2. The gain of the distinct kernel over the whole family ``s | 105``.

   ``gamma(L) = min_n  sum_{s | 105} hw(s) * #{J : sum 2^j = n mod s} / C(L,5)``,
   with ``hw(s) = prod_{p | s} 1/(p-2)`` for square-free odd ``s``.  The counts are
   obtained by enumerating the "patterns" of a five-element subset over the residue
   classes modulo ``ord(s)``: ``2^j mod s`` only depends on ``j mod ord(s)``, so the
   power sum depends only on the pattern ``m = (m_0..m_{ord-1})``, whose multiplicity
   is ``prod_c C(cap_c, m_c)``.  For ``ord(105) = 12`` there are 4368 patterns.

   The exact asymptotic floor of ``gamma`` is ``356651/248832 = 1 + 107819/248832``:
   the asymptotic density of residue ``r`` modulo ``s`` is
   ``#{e in (Z/ord(s))^5 : sum 2^{e_i} = r mod s} / ord(s)^5``, the ``s = 1`` term is
   always ``1``, and ``min_n`` is taken over ``n mod 105``.

Run: ``python3 -B research/verify_mod3_gain.py``
"""

from fractions import Fraction
from itertools import product
from math import comb

DIV105 = (1, 3, 5, 7, 15, 21, 35, 105)
SCAN_LO = 28
SCAN_HI = 480
SEVEN_FIFTHS = Fraction(7, 5)
FLOOR = Fraction(356651, 248832)


def ord_two(s):
    """The multiplicative order of 2 in ZMod s (s odd)."""
    if s == 1:
        return 1
    k = 1
    v = 2 % s
    while v != 1:
        v = (v * 2) % s
        k += 1
    return k


def hw(s):
    """hw(s) = prod_{p | s, p odd prime} 1/(p-2); zero unless s is square-free and odd."""
    def square_free(n):
        d = 2
        while d * d <= n:
            if n % (d * d) == 0:
                return False
            d += 1
        return True

    if s % 2 == 0 or not square_free(s):
        return Fraction(0)
    r = Fraction(1)
    p = 3
    n = s
    while p * p <= n:
        if n % p == 0:
            r /= Fraction(p - 2)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        r /= Fraction(n - 2)
    return r


def caps(length, order):
    """cap_c = #{j in [1, length] : j = c mod order}."""
    c = [0] * order
    for j in range(1, length + 1):
        c[j % order] += 1
    return c


def patterns(order, total=5):
    """All patterns (m_0..m_{order-1}) with sum m = total."""
    def rec(prefix, remaining):
        if len(prefix) == order - 1:
            yield prefix + [remaining]
            return
        for v in range(remaining + 1):
            yield from rec(prefix + [v], remaining - v)
    yield from rec([], total)


def fiber_counts(length, s):
    """fib[r] = #{five-element subsets of [1, length] whose power sum is r mod s}."""
    order = ord_two(s)
    cp = caps(length, order)
    pow2 = [pow(2, c, s) for c in range(order)] if s > 1 else [0]
    fib = [0] * s
    for m in patterns(order):
        ways = 1
        for c in range(order):
            ways *= comb(cp[c], m[c])
            if ways == 0:
                break
        if ways == 0:
            continue
        r = 0
        for c in range(order):
            r = (r + m[c] * pow2[c]) % s
        fib[r] += ways
    return fib


def gamma(length):
    """gamma(length) = min_n sum_{s | 105} hw(s) * fib_s(n mod s) / C(length,5)."""
    total = comb(length, 5)
    fibs = {s: fiber_counts(length, s) for s in DIV105}
    best = None
    for n in range(105):
        acc = Fraction(0)
        for s in DIV105:
            h = hw(s)
            if h == 0:
                continue
            acc += h * fibs[s][n % s]
        value = acc / total
        if best is None or value < best:
            best = value
    return best


def asymptotic_density(s):
    """d_s(r) = #{e in (Z/ord(s))^5 : sum 2^{e_i} = r mod s} / ord(s)^5."""
    order = ord_two(s)
    cnt = [0] * s
    pow2 = [pow(2, c, s) for c in range(order)]
    for e in product(range(order), repeat=5):
        cnt[sum(pow2[x] for x in e) % s] += 1
    return [Fraction(c, order ** 5) for c in cnt]


def gamma_floor():
    """The exact asymptotic floor of gamma, and the residue class that attains it."""
    dens = {s: asymptotic_density(s) for s in DIV105 if s > 1}
    best = None
    argmin = None
    for n in range(105):
        acc = Fraction(1)
        for s, d in dens.items():
            acc += hw(s) * d[n % s]
        if best is None or acc < best:
            best = acc
            argmin = n
    return best, argmin, dens


def selfcheck(lengths=(12, 16, 20)):
    """The fibre counts of all moduli must add up to C(L,5)."""
    for length in lengths:
        total = comb(length, 5)
        for s in DIV105:
            if sum(fiber_counts(length, s)) != total:
                raise AssertionError(f"fibre counts for s={s}, L={length} do not sum to C(L,5)")
    print(f"self-check: the fibre counts over s | 105 sum to C(L,5) for L in {list(lengths)}  OK")


def main():
    selfcheck()

    print()
    print("=== gamma over 28 <= L <= 480 ===")
    g28 = gamma(SCAN_LO)
    print(f"  gamma({SCAN_LO}) = {g28} = {float(g28):.12f}")
    if g28 != Fraction(2065207, 1474200):
        raise AssertionError(f"gamma({SCAN_LO}) = {g28} differs from the recorded value")
    if not g28 > SEVEN_FIFTHS:
        raise AssertionError(f"gamma({SCAN_LO}) = {g28} does not exceed 7/5")
    lowest = None
    lowest_at = None
    for length in range(SCAN_LO, SCAN_HI + 1):
        g = gamma(length)
        if not g > SEVEN_FIFTHS:
            raise AssertionError(f"gamma({length}) = {g} does not exceed 7/5")
        if lowest is None or g < lowest:
            lowest = g
            lowest_at = length
    print(f"  every L in [{SCAN_LO}, {SCAN_HI}] satisfies gamma(L) > 7/5")
    print(f"  the minimum of that range is gamma({lowest_at}) = {lowest}")
    print("  note: gamma is not monotone there (it oscillates with period 4)")
    g480 = gamma(SCAN_HI)
    print(f"  gamma({SCAN_HI}) = {g480} = {float(g480):.12f}")

    print()
    print("=== the asymptotic floor ===")
    floor, argmin, dens = gamma_floor()
    print(f"  gamma_floor = {floor} = {float(floor):.12f}   (argmin n = {argmin} mod 105)")
    if floor != FLOOR:
        raise AssertionError(f"gamma_floor = {floor} differs from the recorded value")
    if floor != 1 + Fraction(107819, 248832):
        raise AssertionError("the floor is not 1 + 107819/248832")
    for s in sorted(dens):
        print(f"  s={s:4d} ord={ord_two(s):3d} ord^5={ord_two(s) ** 5:7d} hw={hw(s)}  "
              f"worst density={min(dens[s])}")
    if not g480 < floor:
        raise AssertionError("gamma(480) is not below the floor")

    print()
    print("=== the class-zero density ===")
    d3 = dens[3]
    print(f"  d_3(0) = {d3[0]}   d_3(1) = {d3[1]}   d_3(2) = {d3[2]}")
    if min(d3) != Fraction(5, 16):
        raise AssertionError("the worst asymptotic density modulo three is not 5/16")
    print("  the worst density is 5/16, the same value the module proves to be the")
    print("  supremum of the class-zero density at finite L.")

    print()
    print("all assertions hold")


if __name__ == "__main__":
    main()
