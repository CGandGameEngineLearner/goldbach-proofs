#!/usr/bin/env python3
"""Finite checks for the exact J=4 truncated Mobius identity, outer mu^2(ab)
conditioning, universal CRT inverse legality on conditioned support, and sliver
rational exponents.

This script verifies finite algebra and rational identities only. It does not
prove asymptotic Type-II Weil sums, the Round 7 restricted bridge, Theorem 2B,
or Binary Goldbach.
"""
from __future__ import annotations

from fractions import Fraction
from math import comb, gcd


def mobius(n: int) -> int:
    if n < 1:
        raise ValueError("n must be positive")
    x, primes, p = n, 0, 2
    while p * p <= x:
        if x % p == 0:
            x //= p
            if x % p == 0:
                return 0
            primes += 1
        p = 3 if p == 2 else p + 2
    if x > 1:
        primes += 1
    return -1 if primes & 1 else 1


def euler_phi(n: int) -> int:
    res = n
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            res -= res // p
        p = 3 if p == 2 else p + 2
    if x > 1:
        res -= res // x
    return res


def conv(a: list[int], b: list[int], nmax: int) -> list[int]:
    out = [0] * (nmax + 1)
    for d in range(1, nmax + 1):
        if a[d] == 0:
            continue
        for e in range(1, nmax // d + 1):
            if b[e]:
                out[d * e] += a[d] * b[e]
    return out


def power(f: list[int], j: int, nmax: int) -> list[int]:
    delta = [0] * (nmax + 1)
    delta[1] = 1
    out = delta
    for _ in range(j):
        out = conv(out, f, nmax)
    return out


def check_hb_mu_identity() -> None:
    checked = 0
    for z in range(2, 9):
        nmax = z**4
        mu_z = [0] * (nmax + 1)
        one = [0] + [1] * nmax
        for n in range(1, z + 1):
            mu_z[n] = mobius(n)

        terms = []
        for j in range(1, 5):
            terms.append(conv(power(mu_z, j, nmax), power(one, j - 1, nmax), nmax))

        for n in range(1, nmax + 1):
            rhs = sum(
                (-1) ** (j - 1) * comb(4, j) * terms[j - 1][n]
                for j in range(1, 5)
            )
            assert rhs == mobius(n), (z, n, rhs, mobius(n))
            checked += 1

        # Verify j=1 vanishes identically for n > z
        for n in range(z + 1, nmax + 1):
            assert terms[0][n] == 0

    assert [(-1) ** (j - 1) * comb(4, j) for j in range(1, 5)] == [4, -6, 4, -1]
    print(f"[PASS] J=4 truncated Mobius identity & j=1 sliver vanishing: {checked} exact integer cases")


def check_termwise_squarefree_warning() -> None:
    z, nmax, n = 2, 16, 9
    mu_z = [0] * (nmax + 1)
    one = [0] + [1] * nmax
    for k in range(1, z + 1):
        mu_z[k] = mobius(k)
    j2 = conv(power(mu_z, 2, nmax), one, nmax)
    assert mobius(n) == 0
    assert j2[n] == 1
    print("[PASS] finite witness: unconditioned j=2 summand is nonzero at nonsquarefree n=9")


def check_outer_squarefree_hb_factorization() -> None:
    """Verify mu(m) = sum_{j=1}^4 (-1)^{j-1} C(4,j) sum_{ab=m} mu^2(a) mu^2(b) 1_{(a,b)=1} alpha_j(a) beta_j(b)."""
    checked = 0
    for z in range(2, 7):
        nmax = z**4
        mu_vals = [0] + [mobius(n) for n in range(1, nmax + 1)]
        mu2 = [v * v for v in mu_vals]
        mu_z = [mu_vals[n] if n <= z else 0 for n in range(nmax + 1)]
        one = [0] + [1] * nmax

        # Split each j-term into alpha_j = mu_z^{*j} and beta_j = 1^{*(j-1)}
        alphas = [power(mu_z, j, nmax) for j in range(1, 5)]
        betas = [power(one, j - 1, nmax) for j in range(1, 5)]

        for m in range(1, nmax + 1):
            total = 0
            for j in range(1, 5):
                c_j = (-1) ** (j - 1) * comb(4, j)
                a_f, b_f = alphas[j - 1], betas[j - 1]
                s = 0
                d = 1
                while d * d <= m:
                    if m % d == 0:
                        e = m // d
                        if mu2[d] and mu2[e] and gcd(d, e) == 1:
                            s += a_f[d] * b_f[e]
                        if d != e and mu2[e] and mu2[d] and gcd(e, d) == 1:
                            s += a_f[e] * b_f[d]
                    d += 1
                total += c_j * s
            assert total == mu_vals[m], (z, m, total, mu_vals[m])
            checked += 1
    print(f"[PASS] outer mu^2(ab) = mu^2(a)mu^2(b)1_(a,b)=1 HB factorization: {checked} exact cases")


def check_local_normalization() -> None:
    for p in (3, 5, 7, 11):
        d1 = Fraction(p - 1, p**3)
        d2 = Fraction((p - 1) ** 2, p**4)
        d3 = Fraction((p - 1) ** 3, p**5)
        assert d1 - 2 * d2 + d3 == Fraction(p - 1, p**5)
        renorm = Fraction(p, p - 1)
        assert d2 * renorm == d1
        assert d3 * renorm**2 == d1
    print("[PASS] exact rational local 1/p defect and 1/phi(p) normalization identity")


def check_crt_gcd_obstruction_and_conditioned_closure() -> None:
    # Unconditioned obstruction witness
    a, b1, b2 = 1, 15, 63
    g = gcd(b1, b2)
    b1p, b2p = b1 // g, b2 // g
    assert g == 3 and (b1p, b2p) == (5, 21)
    assert gcd(b1p, b2p) == 1
    assert gcd(b2p, a * b1) == 3
    assert mobius(b2) == 0  # eliminated by mu^2(b2)

    # Exhaustive verification on conditioned squarefree coprime support
    sqfree = [n for n in range(1, 41) if mobius(n) != 0]
    triples = 0
    for av in sqfree:
        for b1v in sqfree:
            if gcd(av, b1v) != 1:
                continue
            assert Fraction(euler_phi(av), euler_phi(av * b1v)) == Fraction(1, euler_phi(b1v))
            for b2v in sqfree:
                if gcd(av, b2v) != 1:
                    continue
                gv = gcd(b1v, b2v)
                b1pv, b2pv = b1v // gv, b2v // gv
                cv = av * gv
                assert gcd(gv, b1pv) == 1 and gcd(gv, b2pv) == 1 and gcd(b1pv, b2pv) == 1
                assert gcd(cv, b1pv) == 1 and gcd(cv, b2pv) == 1
                assert gcd(b2pv, av * b1v) == 1 and gcd(b1pv, av * b2v) == 1
                triples += 1
    print(f"[PASS] unconditioned CRT witness (1,15,63) & universal CRT legality on {triples} conditioned triples")


def check_sliver_v24_exponents() -> None:
    tau = Fraction(77, 76)
    ax_min = Fraction(49, 100)
    ax_max = tau - ax_min
    r_cut = Fraction(4, 25)
    assert ax_max == Fraction(497, 950)
    assert ax_max - r_cut == Fraction(69, 190)
    assert tau - r_cut == Fraction(1621, 1900)
    assert tau - r_cut / 2 == Fraction(1773, 1900)
    assert Fraction(1621, 1900) < 1 and Fraction(1773, 1900) < 1
    print("[PASS] v2.4.0 sliver exponents: A_max=69/190, L_err=1621/1900, Z_mode=1773/1900")


def main() -> None:
    check_hb_mu_identity()
    check_termwise_squarefree_warning()
    check_outer_squarefree_hb_factorization()
    check_local_normalization()
    check_crt_gcd_obstruction_and_conditioned_closure()
    check_sliver_v24_exponents()
    print("[SCOPE] Finite algebra and exact rationals only; no asymptotic or Goldbach claim verified.")


if __name__ == "__main__":
    main()
