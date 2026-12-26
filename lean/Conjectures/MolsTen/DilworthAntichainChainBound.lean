import Mathlib

theorem Conjectures.MolsTen.DilworthAntichainChainBound : ∀ (α : Type) [PartialOrder α] [DecidableEq α] (k : ℕ) (A : Finset α) (c : α → Fin k), (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ≤ b) → (∀ a b, c a = c b → a ≤ b ∨ b ≤ a) → A.card ≤ k := by
  intro α _ _ k A c hanti hchain
  calc A.card ≤ Finset.univ.card := by
        apply Finset.card_le_card_of_injOn c
        · intro a _
          exact Finset.mem_univ (c a)
        · intro a ha b hb hcab
          by_contra hne
          rcases hchain a b hcab with h | h
          · exact hanti a ha b hb hne h
          · exact hanti b hb a ha (fun hba => hne hba.symm) h
    _ = k := by simp
