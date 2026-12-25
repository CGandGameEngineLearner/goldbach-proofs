import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctNonSelfInverseElement : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ z : G, z ≠ 1 ∧ z ≠ z⁻¹ ∧ z ^ 2 ≠ 1) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  classical
  by_cases hex : ∃ z : G, z ≠ 1 ∧ z ≠ z⁻¹ ∧ z ^ 2 ≠ 1
  · exact hex
  exfalso
  push_neg at hex
  have hself : ∀ z : G, z ≠ 1 → z = z⁻¹ := by
    intro z hz
    by_contra hne
    have hsq : z ^ 2 = 1 := hex z hz hne
    rw [pow_two] at hsq
    exact hne (by
      calc z = z⁻¹ * (z * z) := by group
        _ = z⁻¹ * 1 := by rw [hsq]
        _ = z⁻¹ := mul_one _)
  have hcomm : ∀ a b : G, a * b = b * a := by
    intro a b
    by_cases ha : a = 1
    · subst ha; simp
    by_cases hb : b = 1
    · subst hb; simp
    by_cases hab : a * b = 1
    · have hba : b = a := by
        calc b = a⁻¹ * (a * b) := by group
          _ = a⁻¹ * 1 := by rw [hab]
          _ = a⁻¹ := mul_one _
          _ = a := (hself a ha).symm
      rw [hba]
    · calc a * b = (a * b)⁻¹ := hself _ hab
        _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
        _ = b * a := by rw [← hself a ha, ← hself b hb]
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
