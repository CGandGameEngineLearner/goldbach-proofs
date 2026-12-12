import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Tfc.CriticalMomentBound : (by
    classical
    exact
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (K : X →L[ℝ] X) (b : X →L[ℝ] ℝ) (C : ℝ), 0 < C →
    (∀ x, ‖x‖ ≤ C * (‖x - K x‖ + |b x|)) →
    ∀ (Y : X) (m : X →L[ℝ] ℝ) (κ : ℝ), b Y = 0 → m Y + κ ≠ 0 →
    let D := C + (1+‖Y‖)*(1+‖m‖*C)/|m Y + κ|;
    let R := fun (x : X) (t : ℝ) =>
      ‖x - K x - t • (Y - K Y)‖ + |b x| + |m x + κ*t|;
    0 < D ∧ ∀ x t, ‖x‖ + |t| ≤ D * R x t) := by
  intro X _ _ K b C hC h Y m κ hb hκ D R
  have hd : 0 < |m Y + κ| := abs_pos.mpr hκ
  constructor
  · unfold D
    positivity
  intro x t
  have hu : ‖x - t • Y‖ ≤ C * R x t := by
    apply (h (x - t • Y)).trans
    rw [map_sub, map_smul, map_sub, map_smul, hb, smul_zero, sub_zero,
      show x - t • Y - (K x - t • K Y) = x - K x - t • (Y - K Y) by
        rw [smul_sub]
        abel]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hC.le
  have hm : |m (x - t • Y)| ≤ ‖m‖ * (C * R x t) := by
    rw [← Real.norm_eq_abs]
    exact (m.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have ht : |t| ≤ (1 + ‖m‖ * C) * R x t / |m Y + κ| := by
    apply (le_div_iff₀ hd).mpr
    calc
      |t| * |m Y + κ| = |(m x + κ*t) - m (x - t • Y)| := by
        rw [← abs_mul, map_sub, map_smul, smul_eq_mul]
        congr 1
        ring
      _ ≤ |m x + κ*t| + |m (x - t • Y)| := abs_sub _ _
      _ ≤ R x t + ‖m‖ * (C * R x t) := by
        exact add_le_add (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (abs_nonneg _))) hm
      _ = _ := by ring
  calc
    ‖x‖ + |t| ≤ (‖x - t • Y‖ + ‖t • Y‖) + |t| := by
      apply add_le_add_left
      simpa only [sub_add_cancel] using norm_add_le (x - t • Y) (t • Y)
    _ = ‖x - t • Y‖ + (1 + ‖Y‖) * |t| := by
      rw [norm_smul, Real.norm_eq_abs]
      ring
    _ ≤ C * R x t + (1 + ‖Y‖) * ((1 + ‖m‖ * C) * R x t / |m Y + κ|) := by
      exact add_le_add hu (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = D * R x t := by unfold D; ring
