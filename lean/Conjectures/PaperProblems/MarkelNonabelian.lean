import Mathlib

theorem Conjectures.PaperProblems.MarkelNonabelian : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∃ a b : G, a * b ≠ b * a) := by
  intro G _ _ _ hdist
  by_contra hcon
  push_neg at hcon
  obtain ⟨z, hz⟩ := exists_ne (1 : G)
  have hzcenter : ∀ g : G, g * z = z * g := fun g => hcon g z
  have key : (ConjClasses.mk z).carrier = {z} := by
    ext h
    constructor
    · intro hh
      have hmk : ConjClasses.mk h = ConjClasses.mk z :=
        ConjClasses.mem_carrier_iff_mk_eq.mp hh
      have hconj : IsConj h z := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      have h1 : c * h = z * c := by
        calc c * h = c * h * c⁻¹ * c := by simp [mul_assoc]
        _ = z * c := by rw [hc]
      have h2 : c * h = c * z := by rw [h1, ← hzcenter c]
      exact Set.mem_singleton_iff.mpr (mul_left_cancel h2)
    · intro hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      exact ConjClasses.mem_carrier_mk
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
  have heq : ConjClasses.mk z = ConjClasses.mk (1 : G) := by
    apply hdist
    rw [key, key1]
    simp
  exact hz (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq))
