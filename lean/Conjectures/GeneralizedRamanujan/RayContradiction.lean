import Mathlib

theorem Conjectures.GeneralizedRamanujan.RayContradiction : (by
  classical
  exact ∀ (d A C b : ℝ) (s : Finset ℕ) (h : ℕ → ℝ), 0 < d → (∀ i ∈ s, h i < 2*A) → ¬ (∀ N : ℕ, ∃ m : ℕ, N < m ∧ ∃ i ∈ s, d*m*(2*A-h i) ≤ C-b)) := by
  intro d A C b s h hd hh H
  classical
  obtain ⟨_,_,i,hi,_⟩ := H 0
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image h ⟨i,hi⟩
  have hp : 0 < d * (2 * A - h j) := mul_pos hd (sub_pos.mpr (hh _ hj))
  obtain ⟨N,hN⟩ := exists_nat_gt ((C-b) / (d * (2*A-h j)))
  obtain ⟨m,hm,k,hk,h⟩ := H N
  have g := (div_lt_iff₀ hp).mp (lt_trans hN (Nat.cast_lt.mpr hm))
  linarith [mul_le_mul_of_nonneg_left (hmax k hk) (by positivity : 0 ≤ d * m)]
