import Mathlib

theorem Conjectures.PaperProblems.MarkelUniqueSingletonClass : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ c : ConjClasses G, Nat.card c.carrier = 1 → c = ConjClasses.mk (1 : G)) := by
  intro G _ _ hdist c hc
  apply hdist
  rw [hc]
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
