import Mathlib

theorem Conjectures.MolsTen.HungarianDualCertificate : ∀ (n : ℕ) (c : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (sigma tau : Equiv.Perm (Fin n)), (∀ i j, u i + v j ≤ c i j) → (∀ i, u i + v (sigma i) = c i (sigma i)) → ∑ i, c i (sigma i) ≤ ∑ i, c i (tau i) := by
  intro n c u v sigma tau hdual htight
  have hsum : ∀ rho : Equiv.Perm (Fin n), ∑ i, (u i + v (rho i)) = (∑ i, u i) + ∑ i, v i := by
    intro rho
    rw [Finset.sum_add_distrib, Equiv.sum_comp rho v]
  calc ∑ i, c i (sigma i) = ∑ i, (u i + v (sigma i)) :=
        Finset.sum_congr rfl fun i _ => (htight i).symm
    _ = ∑ i, (u i + v (tau i)) := by rw [hsum sigma, hsum tau]
    _ ≤ ∑ i, c i (tau i) :=
        Finset.sum_le_sum fun i _ => hdual i (tau i)
