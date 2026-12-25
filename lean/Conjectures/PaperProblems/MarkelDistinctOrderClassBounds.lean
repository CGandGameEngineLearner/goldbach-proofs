import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctOrderClassBounds : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → 6 ≤ Nat.card G ∧ 3 ≤ Nat.card (ConjClasses G)) := by
  intro G _ _ hdist ⟨z, hz⟩
  classical
  -- size of identity class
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
  have hpos : ∀ c : ConjClasses G, 0 < Nat.card c.carrier := by
    intro c
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    haveI : Nonempty (ConjClasses.mk x).carrier := ⟨⟨x, ConjClasses.mem_carrier_mk⟩⟩
    exact Nat.card_pos
  have hmkz1 : ConjClasses.mk z ≠ ConjClasses.mk (1 : G) := by
    intro h
    exact hz (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  have hsz : 2 ≤ Nat.card (ConjClasses.mk z).carrier := by
    have hne : Nat.card (ConjClasses.mk z).carrier ≠ 1 := by
      intro h
      exact hmkz1 (hdist _ _ (by rw [h, hone]))
    have := hpos (ConjClasses.mk z)
    omega
  -- class size divides group order
  have hdvd : Nat.card (ConjClasses.mk z).carrier ∣ Nat.card G := by
    have h : Nat.card (MulAction.orbit (ConjAct G) z) *
        Nat.card (MulAction.stabilizer (ConjAct G) z) = Nat.card (ConjAct G) := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) z)
    rw [ConjAct.orbit_eq_carrier_conjClasses] at h
    refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) z), ?_⟩
    rw [h]
    exact Nat.card_congr ConjAct.toConjAct.toEquiv
  -- a third class exists
  obtain ⟨w, hw1, hwz⟩ : ∃ w : G, ConjClasses.mk w ≠ ConjClasses.mk (1 : G) ∧
      ConjClasses.mk w ≠ ConjClasses.mk z := by
    by_contra hcon
    push_neg at hcon
    have hall : ∀ x : G, x = 1 ∨ x ∈ (ConjClasses.mk z).carrier := by
      intro x
      by_cases hx : ConjClasses.mk x = ConjClasses.mk (1 : G)
      · exact Or.inl (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx))
      · exact Or.inr (ConjClasses.mem_carrier_iff_mk_eq.mpr (hcon x hx))
    -- upper bound |G| ≤ 1 + |class z|
    have hupper : Nat.card G ≤ 1 + Nat.card (ConjClasses.mk z).carrier := by
      have hinj : Function.Injective
          (fun x : G => if h : x = 1 then Sum.inl ()
            else Sum.inr ⟨x, (hall x).resolve_left h⟩ :
            G → Unit ⊕ (ConjClasses.mk z).carrier) := by
        intro a b hab
        by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp_all
      have hle := Nat.card_le_card_of_injective _ hinj
      simpa [Nat.card_sum] using hle
    -- lower bound 1 + |class z| ≤ |G|
    have hlower : 1 + Nat.card (ConjClasses.mk z).carrier ≤ Nat.card G := by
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
            have hmem : (1 : G) ∈ (ConjClasses.mk z).carrier := hab ▸ b.2
            have hmk : ConjClasses.mk (1 : G) = ConjClasses.mk z :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hmem
            exact hmkz1 hmk.symm
        | inr a =>
          cases b with
          | inl b =>
            exfalso
            simp only [Sum.elim_inl, Sum.elim_inr] at hab
            have hmem : (1 : G) ∈ (ConjClasses.mk z).carrier := hab ▸ a.2
            have hmk : ConjClasses.mk (1 : G) = ConjClasses.mk z :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hmem
            exact hmkz1 hmk.symm
          | inr b =>
            simp only [Sum.elim_inr] at hab
            exact congrArg Sum.inr (Subtype.ext hab)
      have hle := Nat.card_le_card_of_injective _ hinj
      simpa [Nat.card_sum] using hle
    have heq : Nat.card G = 1 + Nat.card (ConjClasses.mk z).carrier :=
      le_antisymm hupper hlower
    rw [heq] at hdvd
    have hd1 : Nat.card (ConjClasses.mk z).carrier ∣ 1 := by
      have h := Nat.dvd_sub hdvd (dvd_refl _)
      simpa [Nat.add_sub_cancel_left] using h
    have := Nat.le_of_dvd one_pos hd1
    omega
  -- three pairwise distinct classes with distinct positive sizes
  set a := ConjClasses.mk (1 : G) with ha
  set b := ConjClasses.mk z with hb
  set c := ConjClasses.mk w with hc
  have hab : a ≠ b := fun h => hmkz1 h.symm
  have hac : a ≠ c := fun h => hw1 h.symm
  have hbc : b ≠ c := fun h => hwz h.symm
  have hsa : Nat.card a.carrier = 1 := hone
  have hsb : 2 ≤ Nat.card b.carrier := hsz
  have hsc : 2 ≤ Nat.card c.carrier := by
    have hne : Nat.card c.carrier ≠ 1 := by
      intro h
      exact hw1 (hdist _ _ (by rw [h, hone]))
    have := hpos c
    omega
  have hsab : Nat.card a.carrier ≠ Nat.card b.carrier :=
    fun h => hab (hdist a b h)
  have hsac : Nat.card a.carrier ≠ Nat.card c.carrier :=
    fun h => hac (hdist a c h)
  have hsbc : Nat.card b.carrier ≠ Nat.card c.carrier :=
    fun h => hbc (hdist b c h)
  have hdisj : ∀ {p q : ConjClasses G}, p ≠ q → ∀ x : G,
      x ∈ p.carrier → x ∉ q.carrier := by
    intro p q hpq x hx hxq
    exact hpq ((ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm.trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp hxq))
  constructor
  · have hinj : Function.Injective
        (fun x : a.carrier ⊕ b.carrier ⊕ c.carrier =>
          match x with
          | Sum.inl y => y.1
          | Sum.inr (Sum.inl y) => y.1
          | Sum.inr (Sum.inr y) => y.1) := by
      intro x y hxy
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          simp only at hxy
          exact congrArg Sum.inl (Subtype.ext hxy)
        | inr y =>
          cases y with
          | inl y =>
            simp only at hxy
            exfalso
            exact hdisj hab x.1 x.2 (hxy ▸ y.2)
          | inr y =>
            simp only at hxy
            exfalso
            exact hdisj hac x.1 x.2 (hxy ▸ y.2)
      | inr x =>
        cases x with
        | inl x =>
          cases y with
          | inl y =>
            simp only at hxy
            exfalso
            exact hdisj hab y.1 y.2 (hxy ▸ x.2)
          | inr y =>
            cases y with
            | inl y =>
              simp only at hxy
              exact congrArg (fun t => Sum.inr (Sum.inl t)) (Subtype.ext hxy)
            | inr y =>
              simp only at hxy
              exfalso
              exact hdisj hbc x.1 x.2 (hxy ▸ y.2)
        | inr x =>
          cases y with
          | inl y =>
            simp only at hxy
            exfalso
            exact hdisj hac y.1 y.2 (hxy ▸ x.2)
          | inr y =>
            cases y with
            | inl y =>
              simp only at hxy
              exfalso
              exact hdisj hbc y.1 y.2 (hxy ▸ x.2)
            | inr y =>
              simp only at hxy
              exact congrArg (fun t => Sum.inr (Sum.inr t)) (Subtype.ext hxy)
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_sum, Nat.card_sum] at hle
    omega
  · have hinj : Function.Injective (fun i : Fin 3 => ![a, b, c] i) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hle := Nat.card_le_card_of_injective _ hinj
    simpa using hle
