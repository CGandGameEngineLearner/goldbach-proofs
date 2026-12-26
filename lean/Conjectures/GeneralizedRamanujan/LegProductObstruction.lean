import Mathlib

theorem Conjectures.GeneralizedRamanujan.LegProductObstruction : (by
  classical
  exact ∀ (I : Type) [Fintype I] (p : I → Fin 3) (a b : ℤ) (d e r : ℕ), 0 < r → (Finset.univ.filter fun i => p i=0).card=d*r → (Finset.univ.filter fun i => p i=1).card=e*r → (∑ i, if p i=0 then a else if p i=1 then b else 0)=0 → (d:ℤ)*a+e*b=0) := by
  classical
  intro I _ p a b d e r hr h0 h1 hsum
  have hsplit : ∀ i : I, (if p i = 0 then a else if p i = 1 then b else 0) =
      (if p i = 0 then a else 0) + (if p i = 1 then b else 0) := by
    intro i
    by_cases hp0 : p i = 0
    · have hp1 : p i ≠ 1 := by rw [hp0]; decide
      simp [hp0, hp1]
    · simp [hp0]
  simp_rw [hsplit] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite] at hsum
  simp only [Finset.sum_const, Finset.sum_const_zero, add_zero, smul_zero, nsmul_eq_mul, h0, h1] at hsum
  have hfac : (r : ℤ) * ((d : ℤ) * a + (e : ℤ) * b) = 0 := by
    push_cast at hsum
    linarith
  exact (mul_eq_zero.mp hfac).resolve_left (Nat.cast_ne_zero.mpr hr.ne')
