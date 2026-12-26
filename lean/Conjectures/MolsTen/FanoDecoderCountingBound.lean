import Mathlib

theorem Conjectures.MolsTen.FanoDecoderCountingBound : ∀ (M n : ℕ) (e : Fin M → Fin n) (d : Fin n → Fin M), (Finset.univ.filter (fun i => d (e i) = i)).card ≤ n := by
  intro M n e d
  calc (Finset.univ.filter (fun i => d (e i) = i)).card
      ≤ Finset.univ.card := by
        apply Finset.card_le_card_of_injOn e
        · intro a _
          exact Finset.mem_univ (e a)
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter] at ha
          rw [Finset.mem_coe, Finset.mem_filter] at hb
          calc a = d (e a) := ha.2.symm
            _ = d (e b) := by rw [hab]
            _ = b := hb.2
    _ = n := by simp
