import Mathlib

theorem Conjectures.MolsTen.TournamentKingVertex : ∀ (n : ℕ) (beats : Fin n → Fin n → Bool), 0 < n → (∀ a : Fin n, beats a a = false) → (∀ a b : Fin n, a ≠ b → beats a b = !beats b a) → ∃ v : Fin n, ∀ u : Fin n, u = v ∨ beats v u = true ∨ ∃ w : Fin n, beats v w = true ∧ beats w u = true := by
  intro n beats hn hirr hanti
  classical
  set d : Fin n → ℕ :=
    fun v => (Finset.univ.filter (fun u => beats v u = true)).card with hd
  obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image Finset.univ d
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨v, fun u => ?_⟩
  by_cases huv : u = v
  · exact Or.inl huv
  by_cases hvu : beats v u = true
  · exact Or.inr (Or.inl hvu)
  right
  right
  by_contra hnone
  push_neg at hnone
  have huv' : beats u v = true := by
    have h := hanti v u (Ne.symm huv)
    cases hb : beats u v with
    | true => rfl
    | false =>
      rw [hb] at h
      simp only [Bool.not_false] at h
      exact absurd h hvu
  have hsub : Finset.univ.filter (fun w => beats v w = true)
      ⊆ Finset.univ.filter (fun w => beats u w = true) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    by_cases huw : beats u w = true
    · exact huw
    have hwu : beats w u = true := by
      have hwu' : w ≠ u := by
        rintro rfl
        exact hvu hw
      have h := hanti u w (Ne.symm hwu')
      cases hb : beats w u with
      | true => rfl
      | false =>
        rw [hb] at h
        simp only [Bool.not_false] at h
        exact absurd h huw
    exact absurd (hnone w hw) (by simp [hwu])
  have hssub : Finset.univ.filter (fun w => beats v w = true)
      ⊂ Finset.univ.filter (fun w => beats u w = true) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
    have hvmem : v ∈ Finset.univ.filter (fun w => beats u w = true) := by
      simp [huv']
    rw [← heq] at hvmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvmem
    rw [hirr v] at hvmem
    exact Bool.false_ne_true hvmem
  have hlt := Finset.card_lt_card hssub
  have hle := hvmax u (Finset.mem_univ u)
  simp only [hd] at hle
  omega
