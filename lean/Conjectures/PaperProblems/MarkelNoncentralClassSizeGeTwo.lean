import Mathlib

theorem Conjectures.PaperProblems.MarkelNoncentralClassSizeGeTwo : (∀ (G : Type) [Group G] [Fintype G] (z : G), z ∉ Subgroup.center G → 2 ≤ Nat.card (ConjClasses.mk z).carrier) := by
  intro G _ _ z hz
  have hne1 : Nat.card (ConjClasses.mk z).carrier ≠ 1 := by
    intro hcard
    apply hz
    rw [Subgroup.mem_center_iff]
    intro g
    have hncard : (ConjClasses.mk z).carrier.ncard = 1 := by
      rw [← Nat.card_coe_set_eq]
      exact hcard
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hncard
    have hzmem : z ∈ (ConjClasses.mk z).carrier := ConjClasses.mem_carrier_mk
    have hwmem : g * z * g⁻¹ ∈ (ConjClasses.mk z).carrier := by
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_iff]
      exact ⟨g⁻¹, by group⟩
    rw [ha] at hzmem hwmem
    have hw : g * z * g⁻¹ = z := by
      rw [Set.mem_singleton_iff] at hzmem hwmem
      rw [hwmem, hzmem]
    have h := congrArg (fun x => x * g) hw
    simpa [mul_assoc] using h
  have hpos : 0 < Nat.card (ConjClasses.mk z).carrier := by
    haveI : Nonempty (ConjClasses.mk z).carrier := ⟨⟨z, ConjClasses.mem_carrier_mk⟩⟩
    exact Nat.card_pos
  omega
