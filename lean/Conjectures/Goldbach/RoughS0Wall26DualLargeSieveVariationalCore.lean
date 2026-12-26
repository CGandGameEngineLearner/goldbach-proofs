import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

set_option maxHeartbeats 1200000 in

theorem Conjectures.Goldbach.RoughS0Wall26DualLargeSieveVariationalCore : (by
  classical
  exact
    (∀ (S : Finset ℕ) (mu phi gam : ℕ → ℝ),
      (∀ q ∈ S, 0 < phi q) →
      (∑ q ∈ S, mu q * gam q) ^ 2 ≤
        (∑ q ∈ S, (mu q) ^ 2 / phi q) * (∑ q ∈ S, phi q * (gam q) ^ 2)) ∧
    (∀ (L2 psi a : ℝ), 0 < a →
      (∀ c1 : ℝ, L2 - psi ^ 2 / a ≤ L2 - 2 * c1 * psi + a * c1 ^ 2) ∧
      L2 - 2 * (psi / a) * psi + a * (psi / a) ^ 2 = L2 - psi ^ 2 / a) ∧
    (∀ (N2 L G R2 : ℝ), 0 < N2 → 0 < L → 0 < G → 0 ≤ R2 → R2 < N2 → G ≤ L / 2 →
      N2 * L * (1 / 2 - R2 / (2 * (N2 - R2))) ≤ N2 * L - N2 ^ 2 * G / (N2 - R2)) ∧
    (∀ (θ L : ℝ), 0 < θ → θ < 1 → 0 < L →
      (∫ u in (θ * L)..L, (u - θ * L) ^ 2 * Real.exp u) =
        (((1 - θ) * L) ^ 2 - 2 * ((1 - θ) * L) + 2) * Real.exp L - 2 * Real.exp (θ * L))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S μ φ γ hp
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun i hi => div_nonneg (sq_nonneg _) (hp i hi).le)
      (fun i hi => mul_nonneg (hp i hi).le (sq_nonneg _)) ?_
    intro i hi
    have h := hp i hi
    rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ h.ne']
  · intro L p a ha
    constructor
    · intro c
      field_simp
      linarith only [sq_nonneg (a*c-p)]
    · field_simp
      <;> ring
  · intro N L G R hN hL hG hR hr hg
    have hd : 0 < N-R := sub_pos.mpr hr
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg N),mul_le_mul_of_nonneg_left hg hN.le]
  · intro θ L _ _ _
    let a := θ*L
    let F := fun t : ℝ => ((t-a)^2-2*(t-a)+2)*Real.exp t
    have hi : (∫ t in a..L, (t-a)^2*Real.exp t) = F L-F a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=F) ?_ ?_
      · intro t _
        have h := (hasDerivAt_id' t).sub_const a
        convert ((((h.pow 2).sub (h.const_mul 2)).add_const 2).mul (Real.hasDerivAt_exp t)) using 1
        <;> simp [Pi.sub_apply, Pi.pow_apply, F] <;> ring
      · exact (show Continuous (fun t : ℝ => (t-a)^2*Real.exp t) by fun_prop).intervalIntegrable _ _
    change (∫ t in a..L, (t-a)^2*Real.exp t) = _
    rw [hi]
    unfold F a
    ring
