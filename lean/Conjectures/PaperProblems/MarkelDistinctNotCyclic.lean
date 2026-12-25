import Mathlib

open ConjClasses

theorem Conjectures.PaperProblems.MarkelDistinctNotCyclic : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ¬ IsCyclic G) := by
  rintro G _ _ hd ⟨z,hz⟩ hc
  have hs (x : G) : (ConjClasses.mk x).carrier = {x} := by
    ext y
    rw [mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj, Set.mem_singleton_iff]
    constructor
    · intro hy
      obtain ⟨g,he⟩ := isConj_iff.mp hy.symm
      letI : CommGroup G := IsCyclic.commGroup
      rw [← he, mul_comm g x, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  have h := hd (ConjClasses.mk z) (ConjClasses.mk (1:G)) (by
    simp only [Nat.card_coe_set_eq,hs,Set.ncard_singleton])
  exact hz (by simpa [mk_eq_mk_iff_isConj] using h)
