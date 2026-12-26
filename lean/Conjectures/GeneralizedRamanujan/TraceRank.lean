import Mathlib

theorem Conjectures.GeneralizedRamanujan.TraceRank : (by
  classical
  exact ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (B : ℝ), 0 ≤ B → (∀ i, ‖A i i‖ ≤ B) → (Finset.univ.filter fun i => A i i ≠ 0).card ≤ k → ‖A.trace‖ ≤ k*B) := by
  intro n k A B hB h hk
  classical
  let S := Finset.univ.filter fun i => A i i ≠ 0
  have he : A.trace = ∑ i ∈ S, A i i := by
    change (∑ i, A i i) = _
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hn => by simpa [S] using hn)
  rw [he]
  calc
    _ ≤ ∑ i ∈ S, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i _ => h i
    _ = (S.card : ℝ) * B := by simp
    _ ≤ k * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hB
