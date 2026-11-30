import Mathlib
import Lib.GroupScheme.Tate.LimitEndomorphism

/-!
# The adjoint comparison passes to the iterates and to the limit endomorphism

Let `K` be a field with an ultrametric norm and `σ` a finite set of variables. A power series is
*integral* if all its coefficients have norm `≤ 1`. Let `h` be any power series over `K` (not
assumed integral; think of the logarithmic derivative of a theta function in formal parameters).

This file proves: if the logarithmic derivative `h` satisfies `h ∘ [b] − u·h` integral for one
endomorphism `[b]` (the adjoint comparison (Ad) for an element `b` of the order), then
`h ∘ ε − ζ·h` is integral for the finite-order limit endomorphism `ε = lim [b]^(q^n)` and the
Teichmüller limit `ζ = lim u^(q^n)`: hypothesis `hg` of `Tate.MarkedDefectCoupling`.

## Main results

* `norm_coeff_subst_iter_sub_le`: if `h ∘ F − u·h` is integral, with `F` an integral family with
  constant terms zero and `‖u‖ ≤ 1`, then `h ∘ F^(k) − u^k·h` is integral for every iterate
  `F^(k)` of `F`.
* `norm_coeff_subst_limit_sub_le`: if `h ∘ S n − u n·h` is integral for every `n`, the integral
  families `S n` tend coefficientwise to `E` and the scalars `u n` tend to `v`, then
  `h ∘ E − v·h` is integral.
* `norm_coeff_subst_limit_iter_sub_le`: the two statements combined, for `S n = F^(q^n)` and
  `u n = u₀^(q^n)`; this is the form used with `Tate.LimitEndomorphism.exists_limit_iter`.
-/

open MvPowerSeries Tate.LimitEndomorphism

namespace Tate.AdjointLimit

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {σ : Type*} [Finite σ]

/-- The adjoint comparison passes to the iterates: if `F` is an integral family with constant
terms zero, `‖u‖ ≤ 1`, and `h ∘ F − u·h` is integral, then `h ∘ F^(k) − u^k·h` is integral for
every `k`. The series `h` itself is arbitrary. -/
theorem norm_coeff_subst_iter_sub_le {hs : MvPowerSeries σ K} {F : σ → MvPowerSeries σ K}
    (hFint : ∀ i a, ‖coeff a (F i)‖ ≤ 1) (hF0 : ∀ i, constantCoeff (F i) = 0) {u : K}
    (hu : ‖u‖ ≤ 1) (hF : ∀ a, ‖coeff a (hs.subst F - C u * hs)‖ ≤ 1) (k : ℕ) (a : σ →₀ ℕ) :
    ‖coeff a (hs.subst (iter F k) - C (u ^ k) * hs)‖ ≤ 1 := by
  have hFs := hasSubst_of_constantCoeff_zero hF0
  induction k generalizing a with
  | zero =>
    rw [iter_zero, subst_self, pow_zero, map_one, one_mul, id, sub_self, map_zero, norm_zero]
    exact zero_le_one
  | succ k ih =>
    have hk := hasSubst_of_constantCoeff_zero (constantCoeff_iter hF0 k)
    have e1 : hs.subst (iter F (k + 1)) = (hs.subst (iter F k)).subst F :=
      (subst_comp_subst_apply hk hFs hs).symm
    have e2 : hs.subst (iter F (k + 1)) - C (u ^ (k + 1)) * hs =
        (hs.subst (iter F k) - C (u ^ k) * hs).subst F +
          C (u ^ k) * (hs.subst F - C u * hs) := by
      rw [e1, subst_sub hFs, subst_mul hFs, subst_C, pow_succ, map_mul]
      ring
    rw [e2]
    refine norm_coeff_add_le (norm_coeff_subst_le ih hFint hF0) (fun b ↦ ?_) a
    rw [coeff_C_mul, norm_mul, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg u) hu) (hF b) (norm_nonneg _)
      zero_le_one).trans_eq (mul_one 1)

/-- The adjoint comparison passes to the limit: let `S n` and `E` be integral families with
constant terms zero such that `S n` tends to `E` coefficientwise (congruence up to `c ^ N` below
every degree, `0 ≤ c < 1`), and let the scalars `u n` tend to `v`. If `h ∘ S n − u n·h` is
integral for every `n`, then `h ∘ E − v·h` is integral. The series `h` itself is arbitrary. -/
theorem norm_coeff_subst_limit_sub_le {hs : MvPowerSeries σ K} {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) {S : ℕ → σ → MvPowerSeries σ K} {E : σ → MvPowerSeries σ K}
    (hSint : ∀ n i a, ‖coeff a (S n i)‖ ≤ 1) (hS0 : ∀ n i, constantCoeff (S n i) = 0)
    (hEint : ∀ i a, ‖coeff a (E i)‖ ≤ 1) (hE0 : ∀ i, constantCoeff (E i) = 0)
    (hlim : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i, CongrBelow (c ^ N) m (E i) (S n i)) {u : ℕ → K} {v : K}
    (hu : ∀ N, ∃ n₀, ∀ n ≥ n₀, ‖v - u n‖ ≤ c ^ N)
    (hS : ∀ n a, ‖coeff a (hs.subst (S n) - C (u n) * hs)‖ ≤ 1) (a : σ →₀ ℕ) :
    ‖coeff a (hs.subst E - C v * hs)‖ ≤ 1 := by
  -- a bound `M ≥ 1` for the finitely many coefficients of `hs` which matter
  set s : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le a.degree).toFinset with hs_def
  set M : ℝ := 1 + ‖coeff a hs‖ + ∑ e ∈ s, ‖coeff e hs‖ with hM_def
  have hsum0 : 0 ≤ ∑ e ∈ s, ‖coeff e hs‖ := Finset.sum_nonneg fun e _ ↦ norm_nonneg _
  have hM1 : 1 ≤ M := by
    have := norm_nonneg (coeff a hs)
    linarith
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hMa : ‖coeff a hs‖ ≤ M := by linarith
  have hMe : ∀ e : σ →₀ ℕ, e.degree ≤ a.degree → ‖coeff e hs‖ ≤ M := by
    intro e he
    have hmem : e ∈ s := by
      rw [hs_def, Set.Finite.mem_toFinset]
      exact he
    have h1 : ‖coeff e hs‖ ≤ ∑ e ∈ s, ‖coeff e hs‖ :=
      Finset.single_le_sum (f := fun e ↦ ‖coeff e hs‖) (fun e _ ↦ norm_nonneg _) hmem
    have := norm_nonneg (coeff a hs)
    linarith
  -- `N` with `M * c ^ N ≤ 1`, then `n` beyond both thresholds
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (zero_lt_one.trans_le hM1)) hc1
  have hMN : M * c ^ N ≤ 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ (zero_lt_one.trans_le hM1)).mp hN).le
  have hε : 0 ≤ c ^ N := pow_nonneg hc0 N
  obtain ⟨n₁, hn₁⟩ := hlim N (a.degree + 1)
  obtain ⟨n₂, hn₂⟩ := hu N
  set n := max n₁ n₂ with hn_def
  have hcong := hn₁ n (le_max_left _ _)
  have hun := hn₂ n (le_max_right _ _)
  have hEs := hasSubst_of_constantCoeff_zero hE0
  have hSs := hasSubst_of_constantCoeff_zero (hS0 n)
  -- the two substitutions agree at `a` up to an integral element
  have hdiff : ‖coeff a (hs.subst E) - coeff a (hs.subst (S n))‖ ≤ 1 := by
    rw [coeff_subst hEs, coeff_subst hSs,
      ← finsum_sub_distrib (coeff_subst_finite hEs hs a) (coeff_subst_finite hSs hs a)]
    refine finsum_induction (‖·‖ ≤ 1) (by simp) (fun _ _ ↦ norm_add_le_of_le) fun e ↦ ?_
    simp only [smul_eq_mul]
    by_cases he : a.degree < e.degree
    · rw [coeff_finsuppProd_eq_zero hE0 he, coeff_finsuppProd_eq_zero (hS0 n) he, mul_zero,
        sub_zero, norm_zero]
      exact zero_le_one
    · rw [← mul_sub, norm_mul]
      exact (mul_le_mul (hMe e (not_lt.mp he))
        (congrBelow_finsuppProd hε hEint (hSint n) hcong e a (Nat.lt_succ_self _))
        (norm_nonneg _) hM0).trans hMN
  have hscal : ‖(v - u n) * coeff a hs‖ ≤ 1 := by
    rw [norm_mul, mul_comm]
    exact (mul_le_mul hMa hun (norm_nonneg _) hM0).trans hMN
  have e : coeff a (hs.subst E - C v * hs) = coeff a (hs.subst (S n) - C (u n) * hs) +
      (coeff a (hs.subst E) - coeff a (hs.subst (S n))) - (v - u n) * coeff a hs := by
    simp only [map_sub, coeff_C_mul]
    ring
  rw [e]
  exact norm_sub_le_of_le (norm_add_le_of_le (hS n a) hdiff) hscal

/-- The adjoint comparison for the limit of the iterates `F^(q^n)`: let `F` be an integral family
with constant terms zero, `‖u₀‖ ≤ 1`, and `h ∘ F − u₀·h` integral. If the iterates `F^(q^n)` tend
coefficientwise to an integral family `E` with constant terms zero and the powers `u₀^(q^n)` tend
to `v`, then `h ∘ E − v·h` is integral. This is the form used with
`Tate.LimitEndomorphism.exists_limit_iter`. -/
theorem norm_coeff_subst_limit_iter_sub_le {hs : MvPowerSeries σ K} {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) (q : ℕ) {F E : σ → MvPowerSeries σ K}
    (hFint : ∀ i a, ‖coeff a (F i)‖ ≤ 1) (hF0 : ∀ i, constantCoeff (F i) = 0) {u₀ : K}
    (hu₀ : ‖u₀‖ ≤ 1) (hF : ∀ a, ‖coeff a (hs.subst F - C u₀ * hs)‖ ≤ 1)
    (hEint : ∀ i a, ‖coeff a (E i)‖ ≤ 1) (hE0 : ∀ i, constantCoeff (E i) = 0)
    (hlim : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i, CongrBelow (c ^ N) m (E i) (iter F (q ^ n) i)) {v : K}
    (hu : ∀ N, ∃ n₀, ∀ n ≥ n₀, ‖v - u₀ ^ q ^ n‖ ≤ c ^ N) (a : σ →₀ ℕ) :
    ‖coeff a (hs.subst E - C v * hs)‖ ≤ 1 :=
  norm_coeff_subst_limit_sub_le (S := fun n ↦ iter F (q ^ n)) (u := fun n ↦ u₀ ^ q ^ n) hc0 hc1
    (fun n ↦ norm_coeff_iter_le hFint hF0 (q ^ n)) (fun n ↦ constantCoeff_iter hF0 (q ^ n))
    hEint hE0 hlim hu (fun n ↦ norm_coeff_subst_iter_sub_le hFint hF0 hu₀ hF (q ^ n)) a

end Tate.AdjointLimit
