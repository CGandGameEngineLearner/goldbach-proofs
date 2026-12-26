import Mathlib

theorem Conjectures.MolsTen.RamseyThreeThreeBound : ∀ (adj : Fin 6 → Fin 6 → Bool), (∀ x y : Fin 6, adj x y = adj y x) → (∀ x : Fin 6, adj x x = false) → (∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ adj x y = true ∧ adj x z = true ∧ adj y z = true) ∨ (∃ x y z : Fin 6, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ adj x y = false ∧ adj x z = false ∧ adj y z = false) := by
  intro adj hsymm hirr
  classical
  have hfalse : ∀ u w : Fin 6, adj u w ≠ true → adj u w = false := by
    intro u w h
    cases h2 : adj u w with
    | false => rfl
    | true => exact absurd h2 h
  have pick3 : ∀ S : Finset (Fin 6), 3 ≤ S.card →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro S hS
    have hpos : 0 < S.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have h1 : 2 ≤ (S.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    rw [Finset.mem_erase] at hb
    have h2 : 1 ≤ ((S.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb.1, hb.2⟩)]
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
    rw [Finset.mem_erase] at hc
    rw [Finset.mem_erase] at hc
    exact ⟨a, ha, b, hb.2, c, hc.2.2, Ne.symm hb.1, Ne.symm hc.2.1,
      Ne.symm hc.1⟩
  set x0 : Fin 6 := 0 with hx0
  set N : Finset (Fin 6) :=
    (Finset.univ.erase x0).filter (fun z => adj x0 z = true) with hN
  set M : Finset (Fin 6) :=
    (Finset.univ.erase x0).filter (fun z => ¬ adj x0 z = true) with hM
  have hsum : N.card + M.card = 5 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.erase x0) (fun z => adj x0 z = true)
    have hcard : (Finset.univ.erase x0).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ,
        Fintype.card_fin]
    rw [hcard] at h
    exact h
  by_cases hN3 : 3 ≤ N.card
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := pick3 N hN3
    rw [hN] at ha hb hc
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      at ha hb hc
    -- ha : a ≠ x0 ∧ adj x0 a = true, etc.
    by_cases hab2 : adj a b = true
    · exact Or.inl ⟨x0, a, b, Ne.symm ha.1, Ne.symm hb.1, hab, ha.2, hb.2,
        hab2⟩
    by_cases hac2 : adj a c = true
    · exact Or.inl ⟨x0, a, c, Ne.symm ha.1, Ne.symm hc.1, hac, ha.2, hc.2,
        hac2⟩
    by_cases hbc2 : adj b c = true
    · exact Or.inl ⟨x0, b, c, Ne.symm hb.1, Ne.symm hc.1, hbc, hb.2, hc.2,
        hbc2⟩
    exact Or.inr ⟨a, b, c, hab, hac, hbc, hfalse a b hab2, hfalse a c hac2,
      hfalse b c hbc2⟩
  · have hM3 : 3 ≤ M.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := pick3 M hM3
    rw [hM] at ha hb hc
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      at ha hb hc
    have ha2 : adj x0 a = false := hfalse x0 a ha.2
    have hb2 : adj x0 b = false := hfalse x0 b hb.2
    have hc2 : adj x0 c = false := hfalse x0 c hc.2
    by_cases hab2 : adj a b = true
    · by_cases hac2 : adj a c = true
      · by_cases hbc2 : adj b c = true
        · exact Or.inl ⟨a, b, c, hab, hac, hbc, hab2, hac2, hbc2⟩
        · exact Or.inr ⟨x0, b, c, Ne.symm hb.1, Ne.symm hc.1, hbc, hb2, hc2,
            hfalse b c hbc2⟩
      · exact Or.inr ⟨x0, a, c, Ne.symm ha.1, Ne.symm hc.1, hac, ha2, hc2,
          hfalse a c hac2⟩
    · exact Or.inr ⟨x0, a, b, Ne.symm ha.1, Ne.symm hb.1, hab, ha2, hb2,
        hfalse a b hab2⟩
