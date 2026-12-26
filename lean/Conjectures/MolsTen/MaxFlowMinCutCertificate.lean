import Mathlib

theorem Conjectures.MolsTen.MaxFlowMinCutCertificate : ∀ (n : ℕ) (cap f : Fin n → Fin n → ℝ) (s t : Fin n) (S : Finset (Fin n)), s ∈ S → t ∉ S → (∀ i j, 0 ≤ f i j) → (∀ i j, f i j ≤ cap i j) → (∀ i, i ≠ s → i ≠ t → (∑ j, f i j) - ∑ j, f j i = 0) → (∑ j, f s j) - ∑ j, f j s ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, cap i j := by
  intro n cap f s t S hs ht hf hcap hcons
  have hnet : ∀ i, (∑ j, f i j) - ∑ j, f j i = ∑ j, (f i j - f j i) :=
    fun i => (Finset.sum_sub_distrib _ _).symm
  have hsumS : ∑ i ∈ S, ((∑ j, f i j) - ∑ j, f j i)
      = (∑ j, f s j) - ∑ j, f j s := by
    apply Finset.sum_eq_single s
    · intro i hi his
      exact hcons i his (fun hit => ht (hit ▸ hi))
    · intro hcon
      exact absurd hs hcon
  have hcross : ∑ i ∈ S, ((∑ j, f i j) - ∑ j, f j i)
      = ∑ i ∈ S, ∑ j ∈ Sᶜ, (f i j - f j i) := by
    have hint : ∑ i ∈ S, ∑ j ∈ S, (f i j - f j i) = 0 := by
      rw [Finset.sum_congr rfl (g := fun i => (∑ j ∈ S, f i j) - ∑ j ∈ S, f j i)
        (fun i _ => Finset.sum_sub_distrib _ _), Finset.sum_sub_distrib,
        Finset.sum_comm, sub_self]
    have hsplit : ∀ i ∈ S, ((∑ j, f i j) - ∑ j, f j i)
        = (∑ j ∈ S, (f i j - f j i)) + ∑ j ∈ Sᶜ, (f i j - f j i) := by
      intro i _
      rw [hnet i, ← Finset.sum_add_sum_compl S (fun j => f i j - f j i)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hint, zero_add]
  rw [← hsumS, hcross]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  linarith [hcap i j, hf j i]
