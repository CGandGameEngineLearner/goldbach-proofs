import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctNonidentityClassHalfBound : (
∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ c : ConjClasses G, c ≠ ConjClasses.mk (1 : G) → 2 ≤ Nat.card c.carrier ∧ Nat.card c.carrier ∣ Nat.card G ∧ 2 * Nat.card c.carrier ≤ Nat.card G
) := by
  classical
  intro G inst hf hinj c hc
  have h1 : Nat.card (ConjClasses.mk (1:G)).carrier = 1 := by
    have he : (ConjClasses.mk (1:G)).carrier = {1} := by
      ext a
      rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_one_right, Set.mem_singleton_iff]
    rw [he, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hh : Nat.card c.carrier ≠ 1 := fun h => hc (hinj _ _ (h.trans h1.symm))
  have ht : Nat.card c.carrier < Nat.card G := by
    have he : (1:G) ∉ c.carrier := fun h => hc (ConjClasses.mem_carrier_iff_mk_eq.mp h).symm
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (p := fun x => x ∈ c.carrier) he
  obtain ⟨g,rfl⟩ := ConjClasses.mk_surjective c
  have pos : 0 < Nat.card (ConjClasses.mk g).carrier := by
    have : Nonempty (ConjClasses.mk g).carrier :=
      ⟨⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
    exact Nat.card_pos
  have hd : Nat.card (ConjClasses.mk g).carrier ∣ Nat.card G := by
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) g
    simp only [← Nat.card_eq_fintype_card, ConjAct.orbit_eq_carrier_conjClasses] at h
    exact ⟨_,h.symm⟩
  refine ⟨by omega,hd,?_⟩
  obtain ⟨k,hk⟩ := hd
  have up : 2 ≤ k := by
    by_contra! lo
    interval_cases k <;> simp_all
  rw [hk,mul_comm]
  exact Nat.mul_le_mul_left _ up
