import Mathlib

open ConjClasses

theorem Conjectures.PaperProblems.MarkelDistinctExponentGeThree : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → 3 ≤ Monoid.exponent G) := by
  rintro G _ _ hd ⟨z,hz⟩
  by_contra! hlt
  have h0 : Monoid.exponent G ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have he : Monoid.exponent G ∣ 2 := by
    rcases (show Monoid.exponent G = 1 ∨ Monoid.exponent G = 2 by omega) with h|h <;> simp [h]
  have inv (x : G) : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by
    rw [← sq]
    exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mp he x)
  have comm (x y : G) : x*y = y*x := by
    calc
      _ = (x*y)⁻¹ := (inv _).symm
      _ = _ := by rw [mul_inv_rev,inv y,inv x]
  have hs (x : G) : (ConjClasses.mk x).carrier = {x} := by
    ext y
    rw [mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj, Set.mem_singleton_iff]
    constructor
    · intro hy
      obtain ⟨g,he⟩ := isConj_iff.mp hy.symm
      rw [← he, comm g x, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  have h := hd (ConjClasses.mk z) (ConjClasses.mk (1:G)) (by
    simp only [Nat.card_coe_set_eq,hs,Set.ncard_singleton])
  exact hz (by simpa [mk_eq_mk_iff_isConj] using h)
