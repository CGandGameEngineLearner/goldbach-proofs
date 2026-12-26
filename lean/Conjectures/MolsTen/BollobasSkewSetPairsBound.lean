import Mathlib

theorem Conjectures.MolsTen.BollobasSkewSetPairsBound : ∀ (n m : ℕ) (A B : Fin m → Finset (Fin n)), (∀ i : Fin m, A i ∩ B i = ∅) → (∀ i j : Fin m, i ≠ j → (A i ∩ B j).Nonempty) → m ≤ 2 ^ n := by
  intro n m A B hself hcross
  have hinj : Function.Injective A := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx⟩ := hcross i j hne
    rw [hij, hself j] at hx
    exact Finset.notMem_empty x hx
  calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ ≤ Fintype.card (Finset (Fin n)) := Fintype.card_le_of_injective A hinj
    _ = 2 ^ n := by simp [Fintype.card_finset, Fintype.card_fin]
