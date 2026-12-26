import Mathlib

theorem Conjectures.GeneralizedRamanujan.JointApproximation : (by
  classical
  exact ∀ (I J : Type) [Fintype I] [Fintype J] (w : I → ℝ) (a : I → J → ℂ) (c : J → ℂ) (ε : ℝ), (∀ i, 0 ≤ w i) → 0 < ε → (∑ i, w i*(∑ j, ‖a i j-c j‖^2)) < ε^2*(∑ i, w i) → ∃ i, 0 < w i ∧ (∑ j, ‖a i j-c j‖^2) < ε^2 ∧ ∀ j, ‖a i j-c j‖ < ε) := by
  classical
  intro I J _ _ w a c ε hw hε hsum
  have hex : ∃ i, 0 < w i ∧ (∑ j, ‖a i j - c j‖ ^ 2) < ε ^ 2 := by
    by_contra h
    push Not at h
    have hterm : ∀ i, ε ^ 2 * w i ≤ w i * (∑ j, ‖a i j - c j‖ ^ 2) := by
      intro i
      rcases eq_or_lt_of_le (hw i) with hzero | hpos
      · rw [← hzero]
        simp
      · calc
          ε ^ 2 * w i = w i * ε ^ 2 := mul_comm _ _
          _ ≤ w i * (∑ j, ‖a i j - c j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (h i hpos) (le_of_lt hpos)
    have hle : ε ^ 2 * (∑ i, w i) ≤ ∑ i, w i * (∑ j, ‖a i j - c j‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hterm i)
    linarith
  rcases hex with ⟨i, hwi, hsum_i⟩
  refine ⟨i, hwi, hsum_i, ?_⟩
  intro j
  have hsingle : ‖a i j - c j‖ ^ 2 ≤ ∑ k, ‖a i k - c k‖ ^ 2 := by
    exact Finset.single_le_sum (fun k _ => sq_nonneg (‖a i k - c k‖)) (Finset.mem_univ j)
  have hsq : ‖a i j - c j‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt hsingle hsum_i
  have habs := sq_lt_sq.mp hsq
  simpa [abs_of_nonneg (norm_nonneg (a i j - c j)), abs_of_pos hε] using habs
