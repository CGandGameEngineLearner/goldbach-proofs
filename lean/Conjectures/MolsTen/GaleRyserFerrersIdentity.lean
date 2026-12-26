import Mathlib

theorem Conjectures.MolsTen.GaleRyserFerrersIdentity : ∀ (m k : ℕ) (r : Fin m → ℕ), ∑ i, min k (r i) = ∑ j ∈ Finset.range k, (Finset.univ.filter (fun i => j < r i)).card := by
  intro m k r
  have hmin : ∀ (k r : ℕ), min k r
      = ∑ j ∈ Finset.range k, (if j < r then 1 else 0) := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [Finset.sum_range_succ, ← ih r]
      by_cases h : k < r
      · rw [if_pos h]
        omega
      · rw [if_neg h]
        omega
  calc ∑ i, min k (r i)
      = ∑ i, ∑ j ∈ Finset.range k, (if j < r i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hmin k (r i)
    _ = ∑ j ∈ Finset.range k, ∑ i, (if j < r i then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range k, (Finset.univ.filter (fun i => j < r i)).card := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_boole _ _
