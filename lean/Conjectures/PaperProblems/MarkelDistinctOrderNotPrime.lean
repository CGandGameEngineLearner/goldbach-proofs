import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctOrderNotPrime : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ¬ Nat.Prime (Nat.card G)) := by
  intro G _ _ hdist ⟨z, hz⟩ hp
  classical
  have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
    have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
      ext h
      constructor
      · intro hh
        have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
          ConjClasses.mem_carrier_iff_mk_eq.mp hh
        have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
        exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
      · intro hh
        rw [Set.mem_singleton_iff] at hh
        subst hh
        exact ConjClasses.mem_carrier_mk
    rw [key1]
    simp
  have hpos : 0 < Nat.card (ConjClasses.mk z).carrier := by
    haveI : Nonempty (ConjClasses.mk z).carrier :=
      ⟨⟨z, ConjClasses.mem_carrier_mk⟩⟩
    exact Nat.card_pos
  have hmkz1 : ConjClasses.mk z ≠ ConjClasses.mk (1 : G) := by
    intro h
    exact hz (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  have hge2 : 2 ≤ Nat.card (ConjClasses.mk z).carrier := by
    have hne : Nat.card (ConjClasses.mk z).carrier ≠ 1 := by
      intro h
      exact hmkz1 (hdist _ _ (by rw [h, hone]))
    omega
  have hdvd : Nat.card (ConjClasses.mk z).carrier ∣ Nat.card G := by
    have h : Nat.card (MulAction.orbit (ConjAct G) z) *
        Nat.card (MulAction.stabilizer (ConjAct G) z) = Nat.card (ConjAct G) := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) z)
    rw [ConjAct.orbit_eq_carrier_conjClasses] at h
    refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) z), ?_⟩
    rw [h]
    exact Nat.card_congr ConjAct.toConjAct.toEquiv
  have hnotmem : (1 : G) ∉ (ConjClasses.mk z).carrier := by
    intro hmem
    exact hmkz1 (ConjClasses.mem_carrier_iff_mk_eq.mp hmem).symm
  have hplus : 1 + Nat.card (ConjClasses.mk z).carrier ≤ Nat.card G := by
    have hinj : Function.Injective
        (fun x : Unit ⊕ (ConjClasses.mk z).carrier =>
          Sum.elim (fun _ => (1 : G)) (fun y => y.1) x) := by
      intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => rfl
        | inr b =>
          exfalso
          simp only [Sum.elim_inl, Sum.elim_inr] at hab
          exact hnotmem (hab ▸ b.2)
      | inr a =>
        cases b with
        | inl b =>
          exfalso
          simp only [Sum.elim_inl, Sum.elim_inr] at hab
          exact hnotmem (hab ▸ a.2)
        | inr b =>
          simp only [Sum.elim_inr] at hab
          exact congrArg Sum.inr (Subtype.ext hab)
    have hle := Nat.card_le_card_of_injective _ hinj
    simpa [Nat.card_sum] using hle
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
