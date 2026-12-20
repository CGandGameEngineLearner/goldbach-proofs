"""Small finite character tables for GoldbachTwist and GoldbachPrimitive.

Only the Python standard library is needed. This tests finite identities, not
any analytic asymptotic or the Goldbach conjecture. No network access.
"""
from cmath import exp, phase
from math import gcd, pi, prod, sqrt
from itertools import combinations
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run without -O, as assertions are part of the checks.")
eps = 1e-7


@lru_cache(None)
def units(q):
    return tuple(a for a in range(q) if gcd(a, q) == 1)


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n+1) if n % d == 0)


def squarefree_divisors(n):
    pp = [d for d in divisors(n) if d > 1 and len(divisors(d)) == 2]
    for k in range(len(pp)+1):
        for primes in combinations(pp, k):
            yield prod(primes), (-1)**k


def table(q):
    """Extend homomorphisms from smaller subgroups, one unit at a time."""
    rows = [{1: 1.+0j}]
    for u in units(q):
        if u in rows[0]:
            continue
        cosets, a = [1], u
        while a not in rows[0]:
            cosets.append(a)
            a = a*u % q
        new = []
        for chi in rows:
            for j in range(len(cosets)):
                z = exp(1j*(phase(chi[a])+2*pi*j)/len(cosets))
                new.append({s*b % q: z**i*w for i, s in enumerate(cosets)
                            for b, w in chi.items()})
        rows = new
    assert len(rows) == len(units(q)) == len(rows[0])
    return rows


def conductor(chi, q):
    return next(d for d in divisors(q)
                if all(abs(w-1) < eps for a, w in chi.items() if (a-1) % d == 0))


def root(chi, q):
    d = conductor(chi, q)
    induced = {a % d: w for a, w in chi.items()}
    assert len(induced) == len(units(d))
    tau = sum(w*exp(2j*pi*a/d) for a, w in induced.items())
    parity = int(chi[q-1].real < 0)
    assert abs(abs(tau)-sqrt(d)) < eps
    return tau / (1j**parity * sqrt(d))


def xi4(t):
    assert t % 2
    return 1 if t % 4 == 1 else -1


def check(N, h):
    q = N*h
    U, rows = units(q), table(q)
    primitive = [psi for psi in rows if conductor(psi, q) == q]
    twists = [xi for xi in table(h) if conductor(xi, h) == h]
    assert len(twists) == h//4
    mob = list(squarefree_divisors(q))
    assert len(primitive) == sum(mu*len(units(q//d)) for d, mu in mob)
    assert primitive
    # Bounded real data, not random and not reflection-symmetric.
    A = {a: ((a*a+a*13+3) % 47-20)/17 for a in U}
    B = {a: ((11*a+q+1) % 37-19)/13 for a in U}
    def bilinear(chi, psi):
        return (sum(chi[a]*A[a] for a in U) *
                sum(psi[a]*B[a] for a in U).conjugate())
    def pair_mod(mod):
        sums = {}
        for b in U:
            sums[b % mod] = sums.get(b % mod, 0.) + B[b]
        return sum(A[a]*sums.get((N-a) % mod, 0.) for a in U)
    lhs = 0j
    for psi in primitive:
        reflected = {b: psi[(N-b) % q] for b in U}
        rebuilt = {b: 0j for b in U}
        for xi in twists:
            chi = {b: psi[b]*xi[b % h] for b in U}
            assert conductor(chi, q) == q
            coeff = sum(chi[b].conjugate()*reflected[b] for b in U)/len(U)
            assert abs(abs(coeff)-2/sqrt(h)) < eps
            for b in U:
                rebuilt[b] += coeff*chi[b]
            lhs += coeff * bilinear(chi, psi)
        assert max(abs(rebuilt[b]-reflected[b]) for b in U) < eps
    rhs = sum(mu*len(units(q//d))*pair_mod(q//d) for d, mu in mob)
    assert abs(lhs-rhs) < eps * (1+abs(rhs)), (N, h, lhs, rhs)
    top_count = 0
    if h == 4:
        top_sum = 0j
        for psi in rows:
            if abs(psi[1+2*N]+1) > eps:
                assert abs(psi[1+2*N]-1) < eps
                continue
            top_count += 1
            chi = {b: psi[b]*xi4(b) for b in U}
            d = conductor(psi, q)
            assert d == conductor(chi, q) and d % 8 == 0
            assert abs(psi[N-1] + (-1)**(N//2)*xi4(q//d)*root(chi, q)/root(psi, q)) < eps
            assert all(abs(psi[N-1]*chi[b]-psi[(N-b) % q]) < eps for b in U)
            top_sum += psi[N-1] * bilinear(chi, psi)
        assert top_count == 2*len(units(N))
        assert abs(top_sum/top_count - (2*pair_mod(q)-pair_mod(2*N))) < eps
    return len(primitive), len(primitive)*len(twists), top_count


if __name__ == "__main__":
    total = [0, 0, 0]
    cases = 0
    for h in (4, 8, 16, 32):
        for n in range(2, 65, 2):
            if n*h > 512:
                continue
            result = check(n, h)
            total = [a+b for a, b in zip(total, result)]
            cases += 1
    print(f"passed {cases} pairs (N,h), even 2 <= N <= 64, h in 4,8,16,32, hN <= 512")
    print(f"primitive columns reconstructed: {total[0]}, nonzero entries: {total[1]}")
    print(f"mod-4 twist and root-number checks (including imprimitive): {total[2]}")
    print(f"complex double precision, comparison tolerance {eps}, not a proof")
