import Mathlib

private theorem moves {G : Type} [Group G]
    (hd : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    (x : G) (hx : x ≠ 1) : ∃ g : G, g * x ≠ x * g := by
  by_contra! c
  have hs (z : G) (h : ∀ y, y * z = z * y) : (ConjClasses.mk z).carrier = {z} := by
    ext y
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
      Set.mem_singleton_iff]
    constructor
    · intro hy
      obtain ⟨g,he⟩ := isConj_iff.mp hy.symm
      rw [← he, h g, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  have e := hd (ConjClasses.mk x) (ConjClasses.mk (1:G)) (by
    simp only [Nat.card_coe_set_eq, hs x c, hs 1 (by simp), Set.ncard_singleton])
  exact hx (by simpa [ConjClasses.mk_eq_mk_iff_isConj] using e)

theorem Conjectures.PaperProblems.MarkelDistinctThreePairwiseNoncommuting : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∃ x y z : G, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x * y ≠ y * x ∧ x * z ≠ z * x ∧ y * z ≠ z * y) := by
  intro G _ _ _ h
  obtain ⟨y,hy⟩ := exists_ne (1:G)
  obtain ⟨x,hx⟩ := moves h y hy
  have a : x * (x*y) ≠ x*y*x := by rw [mul_assoc x y]; exact fun e => hx (mul_left_cancel e)
  have b : y * (x*y) ≠ x*y*y := by rw [← mul_assoc]; exact fun e => hx (mul_right_cancel e.symm)
  have ne {u v : G} (e : u*v ≠ v*u) : u ≠ v := by rintro rfl; exact e rfl
  exact ⟨x,y,x*y,ne hx,ne a,ne b,hx,a,b⟩
