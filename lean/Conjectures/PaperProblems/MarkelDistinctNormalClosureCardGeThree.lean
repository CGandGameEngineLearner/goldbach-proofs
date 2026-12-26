import Mathlib

open Finset

private theorem card_carrier_mk_eq_one_b35 {G : Type} [Group G] {z : G}
    (hz : ∀ g : G, g * z = z * g) : Nat.card (ConjClasses.mk z).carrier = 1 := by
  have hset : (ConjClasses.mk z).carrier = {z} := by
    ext b
    simp only [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff]
    constructor
    · intro hb
      have hconj : IsConj b z := ConjClasses.mk_eq_mk_iff_isConj.mp hb
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      have h1 : b = c⁻¹ * z * c := by
        rw [← hc]; group
      rw [h1, hz c⁻¹]; group
    · intro hb; rw [hb]
  rw [hset]; simp

private theorem exists_not_commute_b35 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    {z : G} (hz : z ≠ 1) : ∃ g : G, g * z ≠ z * g := by
  by_contra hcon
  push_neg at hcon
  have h1 : Nat.card (ConjClasses.mk z).carrier = 1 :=
    card_carrier_mk_eq_one_b35 hcon
  have h2 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 :=
    card_carrier_mk_eq_one_b35 (fun g => by simp)
  have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) := h _ _ (by rw [h1, h2])
  have hconj : IsConj z (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  apply hz
  have hzz : z = c⁻¹ * (1 : G) * c := by rw [← hc]; group
  rw [hzz]; group

private theorem three_le_card_b35 {G : Type} [Group G] [Fintype G]
    {N : Subgroup G} {a b c : G} (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ Nat.card N := by
  classical
  have hsub : ({⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} : Finset N).card ≤ Fintype.card N := by
    calc _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card N := Finset.card_univ
  have h3 : ({⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} : Finset N).card = 3 := by
    apply Finset.card_eq_three.mpr
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩,
      fun hh => hab (congrArg Subtype.val hh), fun hh => hac (congrArg Subtype.val hh),
      fun hh => hbc (congrArg Subtype.val hh), rfl⟩
  rw [Nat.card_eq_fintype_card]
  omega

theorem Conjectures.PaperProblems.MarkelDistinctNormalClosureCardGeThree : ∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ z : G, z ≠ 1 → 3 ≤ Nat.card (Subgroup.normalClosure {z}) := by
  intro G _ _ h z hz
  set N : Subgroup G := Subgroup.normalClosure {z} with hN
  have hzN : z ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton z)
  by_cases hz2 : z ^ 2 = 1
  · obtain ⟨g, hg⟩ := exists_not_commute_b35 h hz
    set b : G := g * z * g⁻¹ with hbdef
    have hbN : b ∈ N := by
      have hnorm : N.Normal := Subgroup.normalClosure_normal
      exact hnorm.conj_mem z hzN g
    have hb1 : b ≠ 1 := by
      intro hb
      apply hz
      have h1 : z = g⁻¹ * b * g := by rw [hbdef]; group
      rw [h1, hb]; group
    have hzb : z ≠ b := by
      intro hzb
      apply hg
      have h1 : g * z = b * g := by rw [hbdef]; group
      rw [← hzb] at h1
      exact h1
    exact three_le_card_b35 (Subgroup.one_mem N) hzN hbN
      (Ne.symm hz) (Ne.symm hb1) hzb
  · have hz2N : z ^ 2 ∈ N := N.pow_mem hzN 2
    have h1z2 : (1 : G) ≠ z ^ 2 := fun hh => hz2 hh.symm
    have hzz2 : z ≠ z ^ 2 := by
      intro hh
      apply hz
      have h1 : z⁻¹ * z = z⁻¹ * z ^ 2 := congrArg (z⁻¹ * ·) hh
      have h2 : z⁻¹ * z ^ 2 = z := by rw [pow_two]; group
      rw [h2, inv_mul_cancel] at h1
      exact h1.symm
    exact three_le_card_b35 (Subgroup.one_mem N) hzN hz2N
      (Ne.symm hz) h1z2 hzz2
