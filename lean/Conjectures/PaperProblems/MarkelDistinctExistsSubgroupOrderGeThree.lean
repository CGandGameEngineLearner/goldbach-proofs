import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctExistsSubgroupOrderGeThree : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ H : Subgroup G, 3 ≤ Nat.card H) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  classical
  have hcore : ∃ z : G, z ≠ z⁻¹ := by
    by_cases hex : ∃ z : G, z ≠ z⁻¹
    · exact hex
    exfalso
    push_neg at hex
    have hcomm : ∀ a b : G, a * b = b * a := by
      intro a b
      calc a * b = (a * b)⁻¹ := hex _
        _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
        _ = b * a := by rw [← hex a, ← hex b]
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
    have hsing : (ConjClasses.mk z0).carrier = {z0} := by
      ext x
      constructor
      · intro hx
        have hmk : ConjClasses.mk x = ConjClasses.mk z0 :=
          ConjClasses.mem_carrier_iff_mk_eq.mp hx
        have hconj : IsConj x z0 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
        obtain ⟨c, hc⟩ := isConj_iff.mp hconj
        apply Set.mem_singleton_iff.mpr
        calc x = c * x * c⁻¹ := by rw [hcomm c x]; group
          _ = z0 := hc
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ConjClasses.mem_carrier_mk
    have hcard : Nat.card (ConjClasses.mk z0).carrier = 1 := by
      rw [hsing]
      simp
    have hmk : ConjClasses.mk z0 = ConjClasses.mk (1 : G) :=
      hdist _ _ (by rw [hcard, hone])
    exact hz0 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
  obtain ⟨z, hz⟩ := hcore
  have hge : 3 ≤ orderOf z := by
    have hpos : 0 < orderOf z := (isOfFinOrder_of_finite z).orderOf_pos
    have hne1 : orderOf z ≠ 1 := by
      intro h
      have h1 : z ^ 1 = 1 := by
        have hp := pow_orderOf_eq_one z
        rw [h] at hp
        exact hp
      rw [pow_one] at h1
      exact hz (by rw [h1]; simp)
    have hne2 : orderOf z ≠ 2 := by
      intro h
      have h2 : z ^ 2 = 1 := by
        have hp := pow_orderOf_eq_one z
        rw [h] at hp
        exact hp
      rw [pow_two] at h2
      exact hz (by
        calc z = z⁻¹ * (z * z) := by group
          _ = z⁻¹ * 1 := by rw [h2]
          _ = z⁻¹ := mul_one _)
    omega
  exact ⟨Subgroup.zpowers z, by rw [Nat.card_zpowers]; exact hge⟩
