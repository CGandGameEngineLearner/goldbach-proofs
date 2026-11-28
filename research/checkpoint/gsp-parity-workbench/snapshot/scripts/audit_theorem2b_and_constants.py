#!/usr/bin/env python3
"""
Independent Pure-Math Rational & Finite-Certificate Verifier
for `goldbach-parity-reduction` (Rounds 0–8).

Zero third-party dependencies (standard library `fractions` and `math` only).
Scope: FINITE-CHECK only. Does NOT verify RH/GRH, asymptotic error terms,
the 9 analytic audit obligations of Round 8 Theorem 2B, or Goldbach positivity.
"""

from fractions import Fraction
import math


def mobius(n: int) -> int:
    if n <= 0:
        raise ValueError("n must be positive")
    if n == 1:
        return 1
    rem = n
    primes = 0
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            rem //= d
            if rem % d == 0:
                return 0
            primes += 1
        d += 1 if d == 2 else 2
    if rem > 1:
        primes += 1
    return -1 if (primes % 2 == 1) else 1


def is_squarefree(n: int) -> bool:
    return mobius(n) != 0


def factor_distinct_primes(n: int) -> list[int]:
    rem = n
    ps = []
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            ps.append(d)
            while rem % d == 0:
                rem //= d
        d += 1 if d == 2 else 2
    if rem > 1:
        ps.append(rem)
    return ps


def check_canonical_F0() -> None:
    # Q_5(x) = x - 29/200 x^2 - 181/500 x^3 + 3/200 x^4 + 9/200 x^5
    q = [
        Fraction(0),
        Fraction(1),
        Fraction(-29, 200),
        Fraction(-181, 500),
        Fraction(3, 200),
        Fraction(9, 200),
    ]
    # Multiply Q_5(x)^2
    q2 = [Fraction(0)] * 11
    for i, ci in enumerate(q):
        for j, cj in enumerate(q):
            q2[i + j] += ci * cj

    # c_F = (1/18) * int_0^1 (x + 2) Q_5(x)^2 dx
    c_F = Fraction(0)
    for k, ck in enumerate(q2):
        c_F += ck * (Fraction(1, k + 2) + Fraction(2, k + 1))
    c_F /= 18

    assert c_F == Fraction(13007023, 519750000), f"Unexpected c_F: {c_F}"
    assert c_F > Fraction(1, 40)

    q1 = sum(q)
    qp1 = sum(k * q[k] for k in range(1, len(q)))
    assert q1 == Fraction(553, 1000)
    assert qp1 == Fraction(-91, 1000)

    f0_mid = Fraction(1, 2) * q1 * q1
    f0_left_deriv = q1 * (q1 + 6 * qp1)
    mid_atom = -2 * f0_left_deriv
    assert f0_mid == Fraction(305809, 2000000)
    assert f0_left_deriv == Fraction(3871, 1000000)
    assert mid_atom == Fraction(-3871, 500000)
    print(f"[PASS] Canonical F_0: c_F = {c_F} ({float(c_F):.10f} > 1/40), atom = {mid_atom}")


def eval_F0(t: float) -> float:
    if t <= 1.0 / 3.0 or t >= 2.0 / 3.0:
        return 0.0
    v = t if t < 1.0 - t else 1.0 - t
    x = 6.0 * v - 2.0
    q = x - (29.0 / 200.0) * x**2 - (181.0 / 500.0) * x**3 + (3.0 / 200.0) * x**4 + (9.0 / 200.0) * x**5
    return v * q * q


def check_round0_early_spectral() -> None:
    kappa_trial = (2 * math.pi) / (math.e ** 2 * (7 * math.pi ** 2 / 3 + 1.25))
    kappa_wide = (8 * math.pi) / (19 * math.e ** 2)
    assert abs(kappa_trial - 0.035023434598) < 1e-11
    assert abs(kappa_wide - 0.179018244879) < 1e-11

    L0 = Fraction(1, 3)
    J = 10
    a1_err = (L0 / 2) * (L0 ** (2 * (J + 1))) / (1 - L0 * L0)
    assert a1_err == Fraction(1, 16 * (3 ** 21))
    assert float(a1_err) < 5.975e-12

    # Fixed central band I = [log(3/2), log(3)] strictly disjoint from (-0.183, 0.224)
    assert 0.224 < math.log(1.5) < math.log(3.0)
    print(
        f"[PASS] Round 0: kappa_trial={kappa_trial:.10f}, "
        f"A1_err={float(a1_err):.6e} < 5.975e-12, band I disjoint from I_g"
    )


def check_round4_v537_certificates() -> None:
    # 1. N=20, p=3 exact sum over 7 <= d, h <= 13 with d + h = 20
    exact_sum = sum(mobius(d) * mobius(20 - d) for d in range(7, 14))
    assert exact_sum == 3

    # 2. v5.37 Table 4: exact F_0-weighted unit central correlation C_a(N_j)/N_j for N_j = 8^j
    expected_table4 = {
        1: (2, 0.0051942683),
        2: (6, 0.0087850390),
        3: (56, 0.0081921121),
        4: (432, 0.0079825512),
    }
    for j, (exp_cnt, exp_val) in expected_table4.items():
        N = 8 ** j
        lo = N // 3
        hi = (2 * N) // 3 + 1
        cnt = 0
        w_sum = 0.0
        for n in range(lo, hi + 1):
            if math.gcd(n, N) == 1 and is_squarefree(n) and is_squarefree(N - n):
                val = eval_F0(n / N)
                if val > 0.0:
                    cnt += 1
                    w_sum += val
        ratio = w_sum / N
        assert cnt == exp_cnt, f"j={j}: got count {cnt}, expected {exp_cnt}"
        assert abs(ratio - exp_val) < 1e-9, f"j={j}: got {ratio:.10f}, expected {exp_val:.10f}"
        assert ratio >= 1.0 / 4000.0
    print("[PASS] Round 4 (v5.37): N=20 exact sum = 3; Table 4 F_0-weighted C_a(8^j)/8^j exact to 1e-9")


def check_round5_v550_constants() -> None:
    # GST-v1.17 single-anchor model margin at z = 1/3 (tau = 2/3)
    margin = 4.0 - 3.0 * (2.0 ** (1.0 / 3.0))
    assert abs(margin - 0.2202368503) < 1e-8
    assert margin > 0.22
    # PF-D slow-arc c=4 second-order factor 4*(log(4)-1) > 0
    pf_c4 = 4.0 * (math.log(4.0) - 1.0)
    assert pf_c4 > 1.54
    print(f"[PASS] Round 5 (v5.50/GST): single-anchor margin={margin:.10f}, 4(log 4 - 1)={pf_c4:.6f} > 0")


def check_round6a_wright_and_counterexamples() -> None:
    # 1. Wright I v2 four rectangles W-R1..W-R4 (verbatim from v5.52)
    rects = [
        ("W-R1", Fraction(5000, 10000), Fraction(5005, 10000), Fraction(160, 10000), Fraction(165, 10000)),
        ("W-R2", Fraction(5005, 10000), Fraction(5020, 10000), Fraction(140, 10000), Fraction(145, 10000)),
        ("W-R3", Fraction(5022, 10000), Fraction(5045, 10000), Fraction(120, 10000), Fraction(125, 10000)),
        ("W-R4", Fraction(5070, 10000), Fraction(5080, 10000), Fraction(75, 10000), Fraction(80, 10000)),
    ]
    for name, h0, h1, nu0, nu1 in rects:
        first_kloos = 15 * h1 + 14 * nu1
        old_val = 33 * h0 + 36 * nu0
        new_val = 33 * h1 + 28 * nu1
        assert first_kloos < 8, f"{name} first_kloos={first_kloos}"
        assert old_val > 17, f"{name} old_val={old_val}"
        assert new_val < 17, f"{name} new_val={new_val}"

    # 2. v5.53 minimal channel non-identity counterexample: P_1 = {3, 5}, rho = 1/3, r = 15
    rho = Fraction(1, 3)
    w_r = lambda d: (1 - rho) ** sum(1 for p in (3, 5) if d % p == 0)
    # ((mu * W) * log)(15) = sum_{d|15} mu(d) W(d) log(15/d)
    # Express as exact coefficient of log(3) and log(5)
    coeff_log3 = Fraction(0)
    coeff_log5 = Fraction(0)
    for d in (1, 3, 5, 15):
        cofactor = 15 // d
        mu_w = mobius(d) * w_r(d)
        if cofactor % 3 == 0:
            coeff_log3 += mu_w
        if cofactor % 5 == 0:
            coeff_log5 += mu_w
    assert coeff_log3 == Fraction(1, 3) and coeff_log5 == Fraction(1, 3)

    # 3. v5.56 N=41 central-support fixed-determinant & cross-time coprimality counterexample
    N, n, k, m0, h0 = 41, 2, 3, 1, 13
    assert n * m0 + k * h0 == N
    m_fn = lambda j: m0 + k * j
    h_fn = lambda j: h0 - n * j
    j1, j2 = 3, 4
    m3, h3 = m_fn(j1), h_fn(j1)
    m4, h4 = m_fn(j2), h_fn(j2)
    assert (m3, h3) == (10, 7) and (m4, h4) == (13, 5)
    assert Fraction(1, 3) <= Fraction(k * h3, N) <= Fraction(2, 3)
    assert Fraction(1, 3) <= Fraction(k * h4, N) <= Fraction(2, 3)
    assert is_squarefree(m3) and is_squarefree(h3) and is_squarefree(m4) and is_squarefree(h4)
    assert math.gcd(m3 * n, h3 * k) == 1 and math.gcd(m4 * n, h4 * k) == 1
    assert math.gcd(m3, h4) == 5 > 1
    assert m3 * h4 - m4 * h3 == N * (j1 - j2)

    # 4. v5.58 Wright II balanced wedge non-emptiness check
    tau = Fraction(77, 76)
    b_mid = Fraction(512, 1000)
    q_lo = tau + Fraction(1, 1000) - b_mid
    q_hi = b_mid - Fraction(1, 1000)
    assert q_lo < q_hi
    print("[PASS] Round 6A: W-R1..W-R4, v5.53 P_1={3,5} coeff=1/3, v5.56 N=41 central (10,7),(13,5) gcd=5, WII wedge")


def check_round6b_quarter_threshold_and_neg_cert() -> None:
    # 1. Explicit 4x4 negative certificate (exact t, s, N from Round 6B)
    ps = [65537, 65539, 65543, 65551]
    qs = [65557, 65563, 65579, 65581]
    t = math.prod(ps)
    s = math.prod(qs)
    N = t + s
    assert t == 18454063264949469499
    assert s == 18485053567850298809
    assert N == 36939116832799768308

    # Enumerate all 16 divisors of t and 16 divisors of s
    def all_divisors(primes_list: list[int]) -> list[tuple[int, int]]:
        divs = [(1, 0)]
        for p in primes_list:
            divs = divs + [(d * p, k + 1) for d, k in divs]
        return divs

    divs_t = all_divisors(ps)
    divs_s = all_divisors(qs)
    thresh_ax = N ** (7 / 16)
    thresh_prod = N ** (77 / 76)

    c_val = 0.0
    for m, km in divs_t:
        if m <= thresh_ax:
            continue
        mu_m = -1 if km % 2 == 1 else 1
        lt = math.log(t / m)
        for A, kA in divs_s:
            if A <= thresh_ax or (m * A) <= thresh_prod:
                continue
            mu_A = -1 if kA % 2 == 1 else 1
            ls = math.log(s / A)
            c_val += mu_m * mu_A * lt * ls

    target = -5.0 * math.log(t) * math.log(s)
    assert abs(c_val - target) / abs(target) < 1e-13

    # 2. Sharp N^{1/4} threshold: all four (3,3) polynomial bounds & H >= 64 gap
    assert Fraction(1) - Fraction(49, 256) - 2 * Fraction(81, 256) == Fraction(45, 256) > Fraction(15, 128)
    assert Fraction(7, 16) - Fraction(81, 256) == Fraction(31, 256) > Fraction(15, 128)
    gap = Fraction(15, 128) - Fraction(3, 64)
    assert gap == Fraction(9, 128) > Fraction(1, 16)
    # Elementary Round 7 sieve constant verification: 3^8 < 2^13 => 6 * 3^56 / 2^96 < 3/16 < log 2
    assert 3 ** 8 < 2 ** 13
    assert Fraction(6 * (3 ** 56), 2 ** 96) < Fraction(3, 16)
    print(f"[PASS] Round 6B: 4x4 cert exact t,s,N & C_N/(log t log s) == -5; (3,3) bounds 45/256, 31/256 > 15/128; gap 9/128 > 1/16")


def check_round7_identities_and_N11166() -> None:
    tau = Fraction(77, 76)
    lhs = Fraction(11, 40) + Fraction(19, 20) * tau
    assert lhs == Fraction(99, 80)
    assert Fraction(791, 800) < Fraction(99, 100)

    margin = Fraction(1, 126) - Fraction(7, 3000)
    assert margin == Fraction(353, 63000)
    assert margin > Fraction(1, 200)

    ratio = Fraction(1245184, 1000)
    assert ratio == Fraction(155648, 125)
    assert float(ratio) == 1245.184

    # Finite check at N = 11166 = 2 * 3 * 1861, central window (N/3, 2N/3) = (3722, 7444)
    # Quarter-roughness condition: p^4 > N (equivalently P^-(n) >= 11 since 11^4 = 14641 > 11166 > 7^4)
    N = 11166
    assert factor_distinct_primes(N) == [2, 3, 1861]
    expected_rank3 = [
        4147, 4199, 4301, 4433, 4807, 5083, 5291, 5423, 5681, 5797, 5863,
        6061, 6149, 6409, 6479, 6721, 6851, 6919, 7163, 7337, 7429,
    ]
    expected_pairs = [
        (3737, 7429),
        (4247, 6919),
        (4687, 6479),
        (4757, 6409),
        (5017, 6149),
    ]
    rank3_rough = []
    semiprime_triple_pairs = []
    for t in range(N // 3 + 1, (2 * N) // 3):
        if math.gcd(t, N) != 1 or not is_squarefree(t):
            continue
        pt = factor_distinct_primes(t)
        if min(pt) ** 4 > N and len(pt) == 3:
            rank3_rough.append(t)
        if min(pt) ** 4 > N and len(pt) == 2:
            s = N - t
            if is_squarefree(s):
                ps = factor_distinct_primes(s)
                if min(ps) ** 4 > N and len(ps) == 3:
                    semiprime_triple_pairs.append((t, s))

    assert rank3_rough == expected_rank3 and len(rank3_rough) == 21
    # Verify (a_3 *_+ a_3)(11166) == 0 (no two rank-3 entries sum to N)
    rank3_set = set(rank3_rough)
    assert all((N - x) not in rank3_set for x in rank3_rough)
    assert semiprime_triple_pairs == expected_pairs and len(semiprime_triple_pairs) == 5
    print(
        f"[PASS] Round 7: 11/40+(19/20)tau=99/80, 1/126-7/3000=353/63000>1/200, "
        f"ratio={float(ratio):.3f}, N=11166 quarter-rough rank3=21, (3,3)-pairs=0, (2,3)-pairs=5"
    )


def check_round8_theorem2b_four_regimes() -> None:
    A0 = Fraction(16, 100)
    tau = Fraction(77, 76)
    ax_min = Fraction(49, 100)
    ax_39 = Fraction(39, 76)
    ax_half = Fraction(1, 2)

    # True sliver polygon: alpha_M >= 49/100, alpha_H >= 49/100, alpha_M + alpha_H <= 77/76
    ax_max_true = tau - ax_min
    assert ax_max_true == Fraction(497, 950)

    def e_type2_off(aM: Fraction, aH: Fraction) -> Fraction:
        return Fraction(11, 8) * aM + Fraction(1, 2) * aH

    def e_type1(aM: Fraction, aH: Fraction) -> Fraction:
        return max(
            A0 + Fraction(3, 2) * aH,
            aM + Fraction(1, 2) * aH,
            A0 + Fraction(1, 2) * aH + (1 - aM),
            1 - Fraction(1, 2) * aH,
        )

    def e_type2_diag(aM: Fraction, aH: Fraction) -> Fraction:
        return Fraction(1, 2) * (1 + aM - A0 + aH)

    # Regime 1: verify_sliver_theorem.py capped vertex (39/76, 1/2)
    r1 = e_type2_off(ax_39, ax_half)
    assert r1 == Fraction(581, 608)
    assert abs(float(r1) - 0.9555921053) < 1e-9

    # Regime 2: handoff table uncoupled (39/76, 39/76)
    r2 = e_type2_off(ax_39, ax_39)
    assert r2 == Fraction(585, 608)
    assert abs(float(r2) - 0.9621710526) < 1e-9

    # Regime 3: handoff prose rounded 0.963
    assert float(r2) < 0.963

    # Regime 4: TRUE SLIVER POLYGON worst corners
    poly_vertices = [
        (ax_min, ax_min),
        (ax_max_true, ax_min),
        (ax_min, ax_max_true),
    ]
    r4_ii_off = max(e_type2_off(m, h) for m, h in poly_vertices)
    r4_i = max(e_type1(m, h) for m, h in poly_vertices)
    r4_diag = max(e_type2_diag(m, h) for m, h in poly_vertices)

    assert r4_ii_off == Fraction(7329, 7600)
    assert abs(float(r4_ii_off) - 0.9643421053) < 1e-9
    assert r4_i == Fraction(359, 380)
    assert abs(float(r4_i) - 0.9447368421) < 1e-9
    assert r4_diag == Fraction(3521, 3800)

    # N_2 / A margins (coupled on true polygon vs uncoupled <= 497/950)
    n2_over_a_coupled = 1 - tau + A0
    n2_over_a_uncoupled = 1 - 2 * ax_max_true + A0
    assert n2_over_a_coupled == Fraction(279, 1900)
    assert abs(float(n2_over_a_coupled) - 0.1468421053) < 1e-9
    assert n2_over_a_uncoupled == Fraction(54, 475)
    assert abs(float(n2_over_a_uncoupled) - 0.1136842105) < 1e-9

    # Conservative small-divisor d <= N^{0.01} additive shift check
    r4_with_d001 = r4_ii_off + Fraction(1, 100)
    assert r4_with_d001 == Fraction(1481, 1520)
    assert r4_with_d001 < 1

    print(
        f"[PASS] Round 8 Thm 2B (AUDIT-PENDING): "
        f"R1={r1} ({float(r1):.6f}), R2={r2} ({float(r2):.6f}), "
        f"TRUE_POLY corner={ax_max_true} -> II_off={r4_ii_off} ({float(r4_ii_off):.6f}), "
        f"TypeI={r4_i} ({float(r4_i):.6f}), +d001={r4_with_d001} ({float(r4_with_d001):.6f} < 1)"
    )


def main() -> None:
    print("=== goldbach-parity-reduction Independent Rational & Finite Verifier ===")
    check_canonical_F0()
    check_round0_early_spectral()
    check_round4_v537_certificates()
    check_round5_v550_constants()
    check_round6a_wright_and_counterexamples()
    check_round6b_quarter_threshold_and_neg_cert()
    check_round7_identities_and_N11166()
    check_round8_theorem2b_four_regimes()
    print("=== ALL CHECKS PASSED (Scope: FINITE-CHECK only; Binary Goldbach remains OPEN) ===")


if __name__ == "__main__":
    main()
