import Mathlib.NumberTheory.Chebyshev
import Conjectures.Goldbach.ExplicitPsiThirdOrder

/-!
# The `f` function of BKLNW Proposition 3

Broadbent–Kadiri–Lumley–Ng–Wilk, *Sharper bounds for the Chebyshev function
θ(x)*, Math. Comp. 90 (2021), Proposition 3, normalise the third-order
correction by

`f(x) = sum_{k=3}^{floor(log x / log 2)} x ^ (1/k - 1/3)`   (their (2.4))

and prove `sum_{k>=3} θ(x^{1/k}) <= (1+α) f(x) x^{1/3}`, then bound `f` by its
values at two points (`f x0` and `f (2^(floor (log x0 / log 2) + 1))`).

This module formalises the definition and the first step exactly, and then gives
a closed-form upper bound for `f` on `x >= e^b`: the terms `k = 3, ..., 8` are
kept individually and the tail is bounded by its value at `k = 9`,

`f x <= sum_{k=3}^{8} exp (-(b * (1/3 - 1/k))) + (N - 8) * exp (-(2 b / 9))`,
`N = floor (log x / log 2)`.

Numerically the bound tracks the paper's tabulated `a₂` (their Corollary 5.1)
closely, at `x = e^b` and without any interval arithmetic:

| b  | N  | this bound | paper `a₂(b)` |
|----|----|-----------|---------------|
| 20 | 28 | 1.56657   | 1.42630       |
| 25 | 36 | 1.29796   | 1.21960       |
| 30 | 43 | 1.15691   | 1.12110       |
| 35 | 50 | 1.08600   | 1.07086       |
| 40 | 57 | 1.04926   | 1.04320       |
| 43 | 62 | 1.03602   | 1.03253       |
| 50 | 72 | 1.01808   | 1.01718       |

So `1.05` versus their `1.043` at `b = 40`, against the `4.847` of the cruder
geometric argument. The remaining gap is their dyadic monotonicity
`f (2^n) > f (2^(n+1))` for `n >= 9` (their (2.5), analytic for `n >= 20` and
numerical for `9 <= n <= 19`), which would need interval arithmetic here.
-/

namespace Conjectures.Goldbach.PsiThirdOrderSum_aux

/-- The `f` function of BKLNW (2.4). -/
noncomputable def psiThirdOrderSum (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 3 ⌊Real.log x / Real.log 2⌋₊, x ^ ((1 : ℝ) / k - 1 / 3)

/-- Proposition 3, first step: after removing `θ(x^{1/2})` and dividing by
`x^{1/3}`, the remaining sum is bounded by `(1 + α) f x`. -/
theorem psiThirdOrder_le_mul_sum {α x : ℝ} (hα : 0 ≤ α) (hx : 4 ≤ x)
    (hθ : ∀ y : ℝ, 2 ≤ y → y ≤ x ^ ((1 : ℝ) / 3) → Chebyshev.theta y ≤ (1 + α) * y) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      (1 + α) * psiThirdOrderSum x * x ^ ((1 : ℝ) / 3) := by
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set N : ℕ := ⌊Real.log x / Real.log 2⌋₊ with hNdef
  have hN2 : 2 ≤ N := by
    rw [hNdef]
    apply Nat.le_floor
    push_cast
    rw [le_div_iff₀ hlog2]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx
    rw [h4] at this
    linarith
  have hpsi : Chebyshev.psi x = Chebyshev.theta x +
      ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    rw [hNdef]
    exact Chebyshev.psi_eq_theta_add_sum_theta hx2
  have hsplit : ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))
      = Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
        ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    have h := Finset.add_sum_Ioc_eq_sum_Icc
      (f := fun n : ℕ => Chebyshev.theta (x ^ ((1 : ℝ) / n))) hN2
    rw [← Finset.Icc_succ_left_eq_Ioc] at h
    exact h.symm
  have hdiff : Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x)
      = ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    rw [hpsi, hsplit, Real.sqrt_eq_rpow]
    ring
  have hterm : ∀ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤
      (1 + α) * (x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / n - 1 / 3)) := by
    intro n hn
    obtain ⟨hn3, hnN⟩ := Finset.mem_Icc.mp hn
    have hn0 : 0 < n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hNle : (n : ℝ) ≤ Real.log x / Real.log 2 := by
      refine le_trans ?_ (Nat.floor_le (by
        apply div_nonneg (Real.log_pos hx1).le hlog2.le))
      exact_mod_cast hnN
    have hy2 : 2 ≤ x ^ ((1 : ℝ) / (n : ℝ)) := by
      have hdiv : Real.log 2 ≤ Real.log x / (n : ℝ) := by
        rw [le_div_iff₀ hnpos]
        calc Real.log 2 * (n : ℝ) = (n : ℝ) * Real.log 2 := by ring
          _ ≤ (Real.log x / Real.log 2) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hNle hlog2.le
          _ = Real.log x := by field_simp
      rw [Real.rpow_def_of_pos hx0]
      have h' : Real.exp (Real.log 2) ≤ Real.exp (Real.log x * (1 / (n : ℝ))) := by
        apply Real.exp_le_exp.mpr
        simpa [div_eq_mul_inv, mul_comm] using hdiv
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h'
    have hy3 : x ^ ((1 : ℝ) / (n : ℝ)) ≤ x ^ ((1 : ℝ) / 3) := by
      apply Real.rpow_le_rpow_of_exponent_le hx1.le
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hn3r
    have h1 := hθ _ hy2 hy3
    have hpow : x ^ ((1 : ℝ) / (n : ℝ)) =
        x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / n - 1 / 3) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    rw [hpow] at h1 ⊢
    exact h1
  have hsum : ∑ n ∈ Finset.Icc 3 N, (1 + α) * (x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / n - 1 / 3))
      = (1 + α) * psiThirdOrderSum x * x ^ ((1 : ℝ) / 3) := by
    rw [psiThirdOrderSum, hNdef, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro n _
    ring
  calc Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x)
      = ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := hdiff
    _ ≤ ∑ n ∈ Finset.Icc 3 N, (1 + α) * (x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / n - 1 / 3)) :=
        Finset.sum_le_sum hterm
    _ = (1 + α) * psiThirdOrderSum x * x ^ ((1 : ℝ) / 3) := hsum

end Conjectures.Goldbach.PsiThirdOrderSum_aux

namespace Conjectures.Goldbach.PsiThirdOrderSum_aux

/-- Closed-form upper bound for `f` on `x >= e^b`: terms `k = 3, ..., 8` are kept
individually, the tail is bounded by its value at `k = 9`. -/
theorem psiThirdOrderSum_le {b x : ℝ} (hb : 0 ≤ b) (hx : Real.exp b ≤ x)
    (hN : 9 ≤ ⌊Real.log x / Real.log 2⌋₊) :
    psiThirdOrderSum x ≤
      (∑ k ∈ Finset.Icc (3 : ℕ) 8, Real.exp (-(b * (1 / 3 - 1 / (k : ℝ))))) +
        (((⌊Real.log x / Real.log 2⌋₊ : ℕ) : ℝ) - 8) * Real.exp (-(2 * b / 9)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos b) hx
  have hlog : b ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos b) hx
    rwa [Real.log_exp] at this
  have hterm : ∀ k ∈ Finset.Icc (3 : ℕ) ⌊Real.log x / Real.log 2⌋₊,
      x ^ ((1 : ℝ) / k - 1 / 3) ≤ Real.exp (-(b * (1 / 3 - 1 / (k : ℝ)))) := by
    intro k hk
    obtain ⟨hk3, _⟩ := Finset.mem_Icc.mp hk
    have hk0 : 0 < k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hcoef : (1 : ℝ) / (k : ℝ) - 1 / 3 ≤ 0 := by
      have h1 : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hk3r
      linarith
    rw [Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    nlinarith [hlog, hcoef]
  have hIcc : Finset.Icc (3 : ℕ) ⌊Real.log x / Real.log 2⌋₊ =
      Finset.Icc (3 : ℕ) 8 ∪ Finset.Icc (9 : ℕ) ⌊Real.log x / Real.log 2⌋₊ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (3 : ℕ) 8) (Finset.Icc (9 : ℕ) ⌊Real.log x / Real.log 2⌋₊) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_Icc] at ha hb
    omega
  rw [psiThirdOrderSum, hIcc, Finset.sum_union hdisj]
  have hhead : ∑ k ∈ Finset.Icc (3 : ℕ) 8, x ^ ((1 : ℝ) / k - 1 / 3) ≤
      ∑ k ∈ Finset.Icc (3 : ℕ) 8, Real.exp (-(b * (1 / 3 - 1 / (k : ℝ)))) := by
    refine Finset.sum_le_sum ?_
    intro k hk
    simp only [Finset.mem_Icc] at hk
    exact hterm k (by simp only [Finset.mem_Icc]; omega)
  have htail : ∑ k ∈ Finset.Icc (9 : ℕ) ⌊Real.log x / Real.log 2⌋₊,
        x ^ ((1 : ℝ) / k - 1 / 3) ≤
      (((⌊Real.log x / Real.log 2⌋₊ : ℕ) : ℝ) - 8) * Real.exp (-(2 * b / 9)) := by
    have hstep : ∀ k ∈ Finset.Icc (9 : ℕ) ⌊Real.log x / Real.log 2⌋₊,
        x ^ ((1 : ℝ) / k - 1 / 3) ≤ Real.exp (-(2 * b / 9)) := by
      intro k hk
      obtain ⟨hk9, hkN⟩ := Finset.mem_Icc.mp hk
      have hk3 : 3 ≤ k := by omega
      refine le_trans (hterm k (by simp only [Finset.mem_Icc]; omega)) ?_
      apply Real.exp_le_exp.mpr
      have hk9r : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      have hinv : (1 : ℝ) / (k : ℝ) ≤ 1 / 9 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 9) hk9r
      have hcoef : (1 / 3 : ℝ) - 1 / (k : ℝ) ≥ 2 / 9 := by
        linarith
      nlinarith [hb, hcoef]
    calc ∑ k ∈ Finset.Icc (9 : ℕ) ⌊Real.log x / Real.log 2⌋₊, x ^ ((1 : ℝ) / k - 1 / 3)
        ≤ ∑ _k ∈ Finset.Icc (9 : ℕ) ⌊Real.log x / Real.log 2⌋₊, Real.exp (-(2 * b / 9)) :=
          Finset.sum_le_sum hstep
      _ = (((⌊Real.log x / Real.log 2⌋₊ : ℕ) : ℝ) - 8) * Real.exp (-(2 * b / 9)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hc : ⌊Real.log x / Real.log 2⌋₊ + 1 - 9 = ⌊Real.log x / Real.log 2⌋₊ - 8 := by omega
          rw [hc, Nat.cast_sub (by omega : 8 ≤ ⌊Real.log x / Real.log 2⌋₊)]
          norm_num
  linarith [hhead, htail]

end Conjectures.Goldbach.PsiThirdOrderSum_aux

namespace Conjectures.Goldbach.PsiThirdOrderSum_aux

/-- Composite form: the third-order correction is at most the closed-form `f`
bound times `(1 + α) x^{1/3}`. -/
theorem thirdOrder_le_of_sum_bound {α b x : ℝ} (hα : 0 ≤ α) (hb : 0 ≤ b) (hx4 : 4 ≤ x)
    (hx : Real.exp b ≤ x) (hN : 9 ≤ ⌊Real.log x / Real.log 2⌋₊)
    (hθ : ∀ y : ℝ, 2 ≤ y → y ≤ x ^ ((1 : ℝ) / 3) → Chebyshev.theta y ≤ (1 + α) * y) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      (1 + α) * ((∑ k ∈ Finset.Icc (3 : ℕ) 8, Real.exp (-(b * (1 / 3 - 1 / (k : ℝ))))) +
        (((⌊Real.log x / Real.log 2⌋₊ : ℕ) : ℝ) - 8) * Real.exp (-(2 * b / 9))) *
        x ^ ((1 : ℝ) / 3) := by
  refine le_trans (psiThirdOrder_le_mul_sum hα hx4 hθ) ?_
  have hx0 : 0 < x := by linarith
  have hsum := psiThirdOrderSum_le hb hx hN
  have h1 : 0 ≤ (1 + α) := by linarith
  have h2 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx0.le _
  have := mul_le_mul_of_nonneg_right hsum h2
  nlinarith [this, h1, h2]

end Conjectures.Goldbach.PsiThirdOrderSum_aux

/-- Entry point: Proposition 3, first step, with the `f` function of BKLNW (2.4). -/
theorem Conjectures.Goldbach.PsiThirdOrderSum {α x : ℝ} (hα : 0 ≤ α) (hx : 4 ≤ x)
    (hθ : ∀ y : ℝ, 2 ≤ y → y ≤ x ^ ((1 : ℝ) / 3) → Chebyshev.theta y ≤ (1 + α) * y) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      (1 + α) * Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x *
        x ^ ((1 : ℝ) / 3) :=
  Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrder_le_mul_sum hα hx hθ
