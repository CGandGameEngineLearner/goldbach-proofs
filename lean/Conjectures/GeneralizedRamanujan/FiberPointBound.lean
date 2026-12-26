import Mathlib

/-!
# Generalized Ramanujan — fiber point bound (Volume 4, C3, S4)

Manuscript: function-field-ramanujan-and-reciprocity, 04-temperedness/paper.md#L236
(step: a family `u` that is square summable after division by the positive weights `w`
is pointwise bounded by a single nonnegative constant times those weights).

The constant is the square root of the total square mass `C = √(∑' i, (u i / w i)^2)`,
obtained from `Summable.le_tsum` plus monotonicity of `Real.sqrt`.
-/

theorem Conjectures.GeneralizedRamanujan.FiberPointBound : (by
  classical
  exact ∀ (I : Type) (w u : I → ℝ), (∀ i, 0 < w i) → Summable (fun i => (u i/w i)^2) → ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |u i| ≤ C*w i) := by
  intro I w u hw hsum
  refine ⟨Real.sqrt (∑' i, (u i / w i) ^ 2), Real.sqrt_nonneg _, fun i => ?_⟩
  have hnonneg : ∀ j, 0 ≤ (u j / w j) ^ 2 := fun j => sq_nonneg _
  have hle : (u i / w i) ^ 2 ≤ ∑' j, (u j / w j) ^ 2 := hsum.le_tsum i (fun j _ => hnonneg j)
  have hroot : |u i / w i| ≤ Real.sqrt (∑' j, (u j / w j) ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg (u i / w i))]
    exact Real.sqrt_le_sqrt (by rw [sq_abs]; exact hle)
  have hpos : 0 < w i := hw i
  have hu : |u i| = |u i / w i| * w i := by
    rw [abs_div, abs_of_pos hpos, div_mul_cancel₀ _ (ne_of_gt hpos)]
  calc |u i| = |u i / w i| * w i := hu
    _ ≤ Real.sqrt (∑' j, (u j / w j) ^ 2) * w i :=
      mul_le_mul_of_nonneg_right hroot (le_of_lt hpos)
