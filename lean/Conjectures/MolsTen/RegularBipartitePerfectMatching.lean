import Mathlib

theorem Conjectures.MolsTen.RegularBipartitePerfectMatching : ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (adj : α → β → Bool) (d : ℕ), Fintype.card α = Fintype.card β → 0 < d → (∀ a : α, (Finset.univ.filter (fun b => adj a b = true)).card = d) → (∀ b : β, (Finset.univ.filter (fun a => adj a b = true)).card = d) → ∃ f : α → β, Function.Bijective f ∧ ∀ a : α, adj a (f a) = true := by
  intro α β _ _ _ _ adj d hcard hd hleft hright
  classical
  set t : α → Finset β := fun a => Finset.univ.filter (fun b => adj a b = true)
    with ht
  have hhall : ∀ s : Finset α, s.card ≤ (s.biUnion t).card := by
    intro s
    have hedge : s.card * d
        = ∑ b ∈ s.biUnion t,
          (s.filter (fun a => adj a b = true)).card := by
      have h1 : s.card * d = ∑ a ∈ s, (t a).card := by
        calc s.card * d = ∑ _a ∈ s, d := by
              simp [Finset.sum_const, Nat.mul_comm]
          _ = ∑ a ∈ s, (t a).card := by
              apply Finset.sum_congr rfl
              intro a _
              show d = (t a).card
              rw [ht]
              exact (hleft a).symm
      rw [h1]
      have h2 : ∀ a ∈ s, (t a).card
          = ∑ b ∈ s.biUnion t, (if adj a b = true then 1 else 0) := by
        intro a ha
        rw [← Finset.card_filter]
        congr 1
        ext b
        simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        constructor
        · intro hb
          exact ⟨⟨a, ha, by simp [ht, hb]⟩, hb⟩
        · rintro ⟨-, hb⟩
          exact hb
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.card_filter]
    have hbound : ∑ b ∈ s.biUnion t,
          (s.filter (fun a => adj a b = true)).card
        ≤ (s.biUnion t).card * d := by
      calc ∑ b ∈ s.biUnion t, (s.filter (fun a => adj a b = true)).card
          ≤ ∑ _b ∈ s.biUnion t, d := by
            apply Finset.sum_le_sum
            intro b _
            calc (s.filter (fun a => adj a b = true)).card
                ≤ (Finset.univ.filter (fun a => adj a b = true)).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
              _ = d := hright b
        _ = (s.biUnion t).card * d := by
            simp [Finset.sum_const]
    rw [← hedge] at hbound
    exact Nat.le_of_mul_le_mul_right hbound hd
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  refine ⟨f, ?_, fun a => ?_⟩
  · exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  · have h := hf_mem a
    simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
