import Mathlib

open Finset

private theorem card_carrier_mk_eq_one_dc_b35 {G : Type} [Group G] {z : G}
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

private theorem exists_not_commute_dc_b35 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    {z : G} (hz : z ≠ 1) : ∃ g : G, g * z ≠ z * g := by
  by_contra hcon
  push_neg at hcon
  have h1 : Nat.card (ConjClasses.mk z).carrier = 1 :=
    card_carrier_mk_eq_one_dc_b35 hcon
  have h2 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 :=
    card_carrier_mk_eq_one_dc_b35 (fun g => by simp)
  have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) := h _ _ (by rw [h1, h2])
  have hconj : IsConj z (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  apply hz
  have hzz : z = c⁻¹ * (1 : G) * c := by rw [← hc]; group
  rw [hzz]; group


theorem Conjectures.PaperProblems.MarkelDistinctDerivedInfCenterEqBot : ∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → derivedSeries G 1 ⊓ Subgroup.center G = ⊥ := by
  intro G _ _ h
  apply le_antisymm _ bot_le
  intro z hz
  have hzcenter : z ∈ Subgroup.center G := (Subgroup.mem_inf.mp hz).2
  have hcomm : ∀ g : G, g * z = z * g := by
    intro g
    exact (Subgroup.mem_center_iff.mp hzcenter) g
  by_cases hz1 : z = 1
  · rw [hz1]; exact Subgroup.one_mem _
  · obtain ⟨g, hg⟩ := exists_not_commute_dc_b35 h hz1
    exact absurd (hcomm g) hg
