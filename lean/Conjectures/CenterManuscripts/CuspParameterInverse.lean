import Mathlib

theorem Conjectures.CenterManuscripts.CuspParameterInverse : (
by
  classical
  exact ∀ (K : Type) [Field K] (d : K), d ≠ 0 → ∀ x y : K, x ≠ 0 → (y^2 = x^2*y+d*x^3 ↔ ∃! u : K, u ≠ 0 ∧ u ≠ d ∧ x*u = (u-d)^2 ∧ y*u = (u-d)^3 ∧ u = d+y/x ∧ d^2/u = x+2*d-u)
) := by
  intro K _ d hd x y hx
  let t := y / x
  have ht : t*x = y := div_mul_cancel₀ y hx
  have equiv : y^2 = x^2*y + d*x^3 ↔ x*(d+t) = t^2 := by
    rw [← ht]
    constructor
    · intro h
      apply mul_left_cancel₀ (pow_ne_zero 2 hx)
      linear_combination -h
    · intro h
      linear_combination -x^2*h
  rw [equiv]
  constructor
  · intro h
    have hu : d + t ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      have h1 : t = 0 := by
        by_contra ht0
        exact pow_ne_zero 2 ht0 h.symm
      exact hd (by linear_combination h0-h1)
    have hne : d+t ≠ d := by
      intro hh
      have h1 : t = 0 := by linear_combination hh
      exact (mul_ne_zero hx hu) (h.trans (by rw [h1]; ring))
    refine ⟨d+t, ⟨hu,hne,?_,?_,rfl,?_⟩,fun u h => h.2.2.2.2.1⟩
    · linear_combination h
    · rw [← ht]
      linear_combination t*h
    · rw [div_eq_iff hu]
      linear_combination -h
  · rintro ⟨u,⟨_,_,he,_,heq,_⟩,_⟩
    change u = d+t at heq
    rw [heq] at he
    linear_combination he
