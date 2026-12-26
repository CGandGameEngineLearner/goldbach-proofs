import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctCenterTrivial : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Subgroup.center G = ⊥) := by
  intro G _ _ hdist
  have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
    have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
      ext h
      constructor
      · intro hh
        have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
          ConjClasses.mem_carrier_iff_mk_eq.mp hh
        have hconj : IsConj h (1 : G) :=
          ConjClasses.mk_eq_mk_iff_isConj.mp hmk
        exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
      · intro hh
        rw [Set.mem_singleton_iff] at hh
        subst hh
        exact ConjClasses.mem_carrier_mk
    rw [key1]
    simp
  apply le_antisymm _ bot_le
  intro z hz
  rw [Subgroup.mem_bot]
  have hzcomm : ∀ g : G, g * z = z * g :=
    Subgroup.mem_center_iff.mp hz
  have hsing : (ConjClasses.mk z).carrier = {z} := by
    ext x
    constructor
    · intro hx
      have hmk : ConjClasses.mk x = ConjClasses.mk z :=
        ConjClasses.mem_carrier_iff_mk_eq.mp hx
      have hconj : IsConj x z := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      apply Set.mem_singleton_iff.mpr
      calc x = c⁻¹ * (c * x * c⁻¹) * c := by group
        _ = c⁻¹ * z * c := by rw [hc]
        _ = z * c⁻¹ * c := by rw [hzcomm c⁻¹]
        _ = z := by group
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ConjClasses.mem_carrier_mk
  have hcard : Nat.card (ConjClasses.mk z).carrier = 1 := by
    rw [hsing]
    simp
  have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) :=
    hdist _ _ (by rw [hcard, hone])
  exact isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
