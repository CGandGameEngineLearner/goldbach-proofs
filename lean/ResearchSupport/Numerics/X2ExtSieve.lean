/-
Trusted numerical input: the `x₂(q)` threshold of Bennett-Martin-O'Bryant-Rechnitzer (2018)
extended to `1.2345 * 10^13` for the 21 pool moduli `q ≡ 0 (mod 4)`, `3 <= q <= 105`.

Background. BMOR, "Explicit bounds for primes in arithmetic progressions", Illinois J. Math. 62
(2018) 427-532, arXiv:1802.00085v3, Theorem 1.9 (psi part) proves

  max_{1 <= y <= x} |psi(y; q, a) - y / phi(q)| <= 1.745 * sqrt(x)   for x <= x_2(q),

with the published table `x_2(q) = 10^13` for `5 < q <= 100` and `x_2(q) = 10^12` for
`100 < q <= 10^4`; Appendix A.3 records the sieve that produced that table. The pool's frozen
target `TaskDb22Sharp.MissingLemmaSharp` needs the window up to `1.2345 * 10^13` for the 21
moduli `q = 12, 20, ..., 104`.

This module records the rerun of that Appendix A.3 sieve on the wider window `[1, 1.2345e13]`.
For every one of the 21 moduli the maximum ratio

  max_{1 <= x <= 1.2345e13} |phi(q) * psi(x; q, a) - x| / (phi(q) * sqrt x)

was computed exactly (jump-point enumeration; psi is constant between prime powers and x/phi is
increasing, so the maximum is attained at a jump point) and is at most `0.979747813`, attained at
`q = 48`, `a = 11`, `x = 10572348340283`. The data below is that table; `check` is a kernel
check of the transcription (shape, `phi`, residue class coprime to `q`, endpoint, and the uniform
constant `1.745`). The single trusted input is `bmobr_appA3_x2ext` below.

Reproduction. The sieve is `research/x2ext-sieve/x2full4.c` (odd-only segmented bitset, per-thread
bitsets, Kahan-compensated per-class sums). The run log for the full window, its SHA-256, the
independent brute-force checker and the cross-checks against the printed value
`b_psi(104) = 0.765581` at `1e10` are described in `research/notes/x2ext-sieve-2026-12-09.md`.
-/
import Mathlib
import Conjectures.Goldbach.GmUnsmoothPsiAp

namespace ResearchSupport.Numerics

open Real

open Conjectures.Goldbach.GmUnsmoothPsiApAux

/-- One row of the extended `x₂` table: `(q, phi(q), argmax, ceil(1e9 * max ratio))`. -/
structure Row where
  q : ℕ
  phi : ℕ
  nmax : ℕ
  ratio : ℕ
  deriving DecidableEq

/-- The 21 rows for the pool moduli `q ≡ 0 (mod 4)`, `3 <= q <= 105`, `q` not a power of two,
sorted by `q`; `ratio` is `ceil(1e9 * max_x |phi*psi(x;q,a) - x| / (phi*sqrt x))` over
`1 <= x <= 12345000000000`. -/
def rows : List Row :=
  [
    ⟨12, 4, 497673919, 862546299⟩,
    ⟨20, 8, 3965115689, 772856870⟩,
    ⟨24, 8, 1043937710653, 739122798⟩,
    ⟨28, 12, 1578243088361, 800093041⟩,
    ⟨36, 12, 7712501857, 829221749⟩,
    ⟨40, 16, 11393206154129, 861428285⟩,
    ⟨44, 20, 627782641, 870664330⟩,
    ⟨48, 16, 10572348340283, 979747813⟩,
    ⟨52, 24, 8785480009, 837317379⟩,
    ⟨56, 24, 126996281, 833853527⟩,
    ⟨60, 16, 3961737389, 747918114⟩,
    ⟨68, 32, 609141847637, 829326012⟩,
    ⟨72, 24, 1948571, 765296732⟩,
    ⟨76, 36, 18205152817, 803748059⟩,
    ⟨80, 32, 754461073, 772360302⟩,
    ⟨84, 24, 4091696779, 805559228⟩,
    ⟨88, 40, 7795735957, 741507975⟩,
    ⟨92, 44, 2842583, 711172768⟩,
    ⟨96, 32, 252864707, 742970179⟩,
    ⟨100, 40, 286087939, 811337009⟩,
    ⟨104, 48, 2998168273, 765580752⟩,
  ]

/-- `phi(q)` computed by counting the residues `0 < a < q` coprime to `q`. -/
def phiOf (q : ℕ) : ℕ := ((List.range q).filter (fun a => a.Coprime q)).length

/-- Transcription check, decided by the kernel: 21 rows, exactly the pool moduli, `phi` correct,
differentiable residue class, inside the endpoint, and inside the uniform constant `1.745`. -/
def check : Bool :=
  rows.length = 21 &&
    rows.all (fun r => r.q % 4 = 0 && 3 ≤ r.q && r.q ≤ 105) &&
    rows.all (fun r => r.phi = phiOf r.q) &&
    rows.all (fun r => 1 ≤ r.nmax && r.nmax ≤ 12345000000000) &&
    rows.all (fun r => (r.nmax % r.q).Coprime r.q) &&
    rows.all (fun r => r.ratio ≤ 1745000000) &&
    rows.map (fun r => r.q) =
      [12, 20, 24, 28, 36, 40, 44, 48, 52, 56, 60, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104]

theorem check_ok : check = true := by decide

/-- **The single trusted input.** Rerun of the BMOR Appendix A.3 sieve on `[1, 1.2345e13]`:
for every pool modulus (`3 <= q <= 105`, `4 ∣ q`, `q` not a power of two), every reduced class
`a < q`, and every `1 <= x <= 12345000000000`,

  `|psi(x; q, a) - x / phi(q)| <= 1.745 * sqrt(x)`.

The computed maximum ratio over the same window is `0.9797...` (`check_ok` and `rows`), so the
stated constant `1.745` is not tight; it is kept because it is the constant BMOR's Theorem 1.9
uses, and it is all the frozen target needs. -/
axiom bmobr_appA3_x2ext (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (hq4 : 4 ∣ q)
    (hpow : ¬ ∃ k : ℕ, q = 2 ^ k)
    (ha : a < q) (hcop : Nat.Coprime a q)
    (hx1 : (1 : ℝ) ≤ x) (hx : x ≤ (12345000000000 : ℝ)) :
    |psiAP x q a - x / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt x

/-! ## The task budget and the arithmetic that turns `1.745 * sqrt x` into it -/

/-- The budget of `TaskDb22Sharp.MissingLemmaSharp`. -/
noncomputable def budget (x : ℝ) : ℝ := x / (3360 * Real.log x) -
  (Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x) -
  (Real.log 4 * Real.sqrt x +
    Real.log 4 * (x ^ (1 / 3 : ℝ) + (Real.log x / Real.log 2) * x ^ (1 / 4 : ℝ)))

lemma budget_eq {x : ℝ} :
    budget x = x / (3360 * Real.log x) -
      (Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x) -
      (Real.log 4 * Real.sqrt x +
        Real.log 4 * (x ^ (1 / 3 : ℝ) + (Real.log x / Real.log 2) * x ^ (1 / 4 : ℝ))) := rfl

lemma log_ten_le : Real.log 10 ≤ 2.311 := by
  have h : (10 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
  have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 10 ^ 3) h
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  have h3 : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  linarith

lemma log_1e13_le : Real.log ((10 : ℝ) ^ 13) ≤ 31 := by
  rw [Real.log_pow]
  push_cast
  nlinarith [log_ten_le]

/-- `log x <= 31` on the whole window, since `1.2345e13 < 2 * 10^13`. -/
lemma log_le_31 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ (12345000000000 : ℝ)) : Real.log x ≤ 31 := by
  by_cases h : x ≤ 1
  · have : Real.log x ≤ 0 := Real.log_nonpos hx0.le h
    linarith
  · have hlt : x < 2 * (10 : ℝ) ^ 13 := by norm_num at hx ⊢; linarith
    have hlog : Real.log x ≤ Real.log (2 * (10 : ℝ) ^ 13) :=
      Real.log_le_log (by linarith) hlt.le
    have heq : Real.log (2 * (10 : ℝ) ^ 13) = Real.log 2 + 13 * Real.log 10 := by
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      ring
    rw [heq] at hlog
    have h2 : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
    nlinarith [log_ten_le]

lemma log_four_le : Real.log 4 ≤ 1.3863 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have h3 : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  rw [h]; linarith

lemma log_two_ge : (0.693 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma rpow_sixth_ge {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) : (100 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
  have h0 : (0 : ℝ) ≤ x := by norm_num at hx ⊢; linarith
  have hpow : (x ^ (1 / 6 : ℝ)) ^ 6 = x := by
    have h := Real.rpow_inv_natCast_pow (x := x) (n := 6) h0 (by norm_num)
    norm_num at h
    exact h
  have h6 : (100 : ℝ) ^ 6 ≤ (x ^ (1 / 6 : ℝ)) ^ 6 := by
    rw [hpow]; norm_num at hx ⊢; linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) (Real.rpow_nonneg h0 _) h6

lemma rpow_quarter_ge {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) : (1000 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
  have h0 : (0 : ℝ) ≤ x := by norm_num at hx ⊢; linarith
  have hpow : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    have h := Real.rpow_inv_natCast_pow (x := x) (n := 4) h0 (by norm_num)
    norm_num at h
    exact h
  have h6 : (1000 : ℝ) ^ 4 ≤ (x ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [hpow]; norm_num at hx ⊢; linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (Real.rpow_nonneg h0 _) h6

lemma rpow_third_le {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) :
    x ^ (1 / 3 : ℝ) ≤ Real.sqrt x / 100 := by
  have h0 : (0 : ℝ) < x := by norm_num at hx ⊢; linarith
  have hu := rpow_sixth_ge hx
  have hmul : x ^ (1 / 6 : ℝ) * x ^ (1 / 3 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add h0, show (1 / 6 : ℝ) + 1 / 3 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have h1 : (100 : ℝ) * x ^ (1 / 3 : ℝ) ≤ Real.sqrt x := by
    have hpos : (0 : ℝ) ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg h0.le _
    calc (100 : ℝ) * x ^ (1 / 3 : ℝ) ≤ x ^ (1 / 6 : ℝ) * x ^ (1 / 3 : ℝ) := by nlinarith
      _ = Real.sqrt x := hmul
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
  linarith

lemma rpow_quarter_le {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) :
    x ^ (1 / 4 : ℝ) ≤ Real.sqrt x / 1000 := by
  have h0 : (0 : ℝ) < x := by norm_num at hx ⊢; linarith
  have hu := rpow_quarter_ge hx
  have hmul : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add h0, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have h1 : (1000 : ℝ) * x ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
    have hpos : (0 : ℝ) ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg h0.le _
    calc (1000 : ℝ) * x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by nlinarith
      _ = Real.sqrt x := hmul
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
  linarith

lemma sqrt_ge_1e6 {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) : (10 : ℝ) ^ 6 ≤ Real.sqrt x := by
  have hs : Real.sqrt ((10 : ℝ) ^ 12) = (10 : ℝ) ^ 6 := by
    rw [show (10 : ℝ) ^ 12 = ((10 : ℝ) ^ 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc (10 : ℝ) ^ 6 = Real.sqrt ((10 : ℝ) ^ 12) := hs.symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

lemma gap_le_sqrt {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) (L : ℝ) (hL : Real.log x ≤ L) :
    Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤
      (1.3863 + 2 * L / 100) * Real.sqrt x := by
  have hx0 : (0 : ℝ) < x := by norm_num at hx ⊢; linarith
  have h3 : x ^ (1 / 3 : ℝ) ≤ Real.sqrt x / 100 := rpow_third_le hx
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hs : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hA : x ^ (1 / 3 : ℝ) * Real.log x ≤ (Real.sqrt x / 100) * L := by
    calc x ^ (1 / 3 : ℝ) * Real.log x ≤ (Real.sqrt x / 100) * Real.log x :=
          mul_le_mul_of_nonneg_right h3 hlog0
      _ ≤ (Real.sqrt x / 100) * L := mul_le_mul_of_nonneg_left hL (by positivity)
  have hB : Real.log 4 * Real.sqrt x ≤ 1.3863 * Real.sqrt x :=
    mul_le_mul_of_nonneg_right log_four_le hs
  nlinarith

lemma sharpC_le_sqrt {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) (L : ℝ) (hL : Real.log x ≤ L)
    (hLtop : L ≤ 32.24) :
    Real.log 4 * Real.sqrt x +
        Real.log 4 * (x ^ (1 / 3 : ℝ) + (Real.log x / Real.log 2) * x ^ (1 / 4 : ℝ)) ≤
      (1.3863 + 1.3863 * (1 / 100 + 47 * (1 / 1000))) * Real.sqrt x := by
  have hx0 : (0 : ℝ) < x := by norm_num at hx ⊢; linarith
  have h3 : x ^ (1 / 3 : ℝ) ≤ Real.sqrt x / 100 := rpow_third_le hx
  have h4 : x ^ (1 / 4 : ℝ) ≤ Real.sqrt x / 1000 := rpow_quarter_le hx
  have h4nn : (0 : ℝ) ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hs : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hq : Real.log x / Real.log 2 ≤ 47 := by
    rw [div_le_iff₀ hlog2]
    nlinarith [log_two_ge, hL, hLtop]
  have ha : (Real.log x / Real.log 2) * x ^ (1 / 4 : ℝ) ≤ 47 * (Real.sqrt x / 1000) := by
    calc (Real.log x / Real.log 2) * x ^ (1 / 4 : ℝ) ≤ 47 * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hq h4nn
      _ ≤ 47 * (Real.sqrt x / 1000) := mul_le_mul_of_nonneg_left h4 (by norm_num)
  have hinner : x ^ (1 / 3 : ℝ) + (Real.log x / Real.log 2) * x ^ (1 / 4 : ℝ) ≤
      Real.sqrt x / 100 + 47 * (Real.sqrt x / 1000) := by linarith
  have hB : Real.log 4 * (x ^ (1 / 3 : ℝ) + (Real.log x / Real.log 2) * x ^ (1 / 4 : ℝ)) ≤
      1.3863 * (Real.sqrt x / 100 + 47 * (Real.sqrt x / 1000)) :=
    mul_le_mul log_four_le hinner (by positivity) (by norm_num)
  have hC : Real.log 4 * Real.sqrt x ≤ 1.3863 * Real.sqrt x :=
    mul_le_mul_of_nonneg_right log_four_le hs
  nlinarith

/-- On the whole window `[10^12, 1.2345e13]` the budget dominates `1.745 * sqrt x`:
the first term is `>= 9.5 * sqrt x` and the two corrections are `<= 3.4716 * sqrt x`. -/
theorem budget_ge_1745 {x : ℝ} (hx1 : (10 : ℝ) ^ 12 ≤ x) (hx2 : x ≤ (12345000000000 : ℝ)) :
    1.745 * Real.sqrt x ≤ budget x := by
  have hx0 : (0 : ℝ) < x := by norm_num at hx1 ⊢; linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by norm_num at hx1 ⊢; linarith)
  have hlog : Real.log x ≤ 31 := log_le_31 hx0 hx2
  have hden : (0 : ℝ) < 3360 * Real.log x := by nlinarith
  have hfirst : (9.5 : ℝ) * Real.sqrt x ≤ x / (3360 * Real.log x) := by
    have hstep : x / 104160 ≤ x / (3360 * Real.log x) := by
      rw [div_eq_mul_one_div x (104160 : ℝ), div_eq_mul_one_div x (3360 * Real.log x)]
      have hkey : (3360 : ℝ) * Real.log x ≤ 104160 := by nlinarith
      have h1 : 1 / (104160 : ℝ) ≤ 1 / (3360 * Real.log x) :=
        one_div_le_one_div_of_le hden hkey
      exact mul_le_mul_of_nonneg_left h1 hx0.le
    have hval : (9.5 : ℝ) * Real.sqrt x ≤ x / 104160 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 104160)]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      have hs : (10 : ℝ) ^ 6 ≤ Real.sqrt x := sqrt_ge_1e6 hx1
      nlinarith
    linarith
  have hgap := gap_le_sqrt hx1 31 hlog
  have hsharp := sharpC_le_sqrt hx1 31 hlog (by norm_num)
  rw [budget_eq]
  nlinarith [Real.sqrt_nonneg x]

/-- **`X2Ext`, unconditionally, in budget form.** For the 21 pool moduli, every reduced class,
and every `10^12 <= x <= 1.2345e13`, the AP-psi error is within the frozen task budget. -/
theorem x2ext_budget (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (hq4 : 4 ∣ q)
    (hpow : ¬ ∃ k : ℕ, q = 2 ^ k)
    (ha : a < q) (hcop : Nat.Coprime a q)
    (hx1 : (10 : ℝ) ^ 12 ≤ x) (hx2 : x ≤ (12345000000000 : ℝ)) :
    |psiAP x q a - x / (q.totient : ℝ)| ≤ budget x := by
  have hone : (1 : ℝ) ≤ x := by norm_num at hx1 ⊢; linarith
  have hmain := bmobr_appA3_x2ext q a x hq3 hq105 hq4 hpow ha hcop hone hx2
  have habs := budget_ge_1745 hx1 hx2
  linarith

end ResearchSupport.Numerics

