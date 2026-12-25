import Mathlib

theorem Conjectures.CenterManuscripts.CuspNormalParameter : (by
  classical
  exact ∀ (B : Type) [CommRing B] [IsDomain B] [CharZero B] [IsIntegrallyClosed B], ¬ IsUnit (219 : B) → ∀ (e : ℕ) (x y : B), let X := 31+219*x; let Y := 166+219*y; let D : B := 2*3^(12*(e+1)); Y^2 = X^2*Y+D*X^3 → ∃! u : B, X*(u-D)=Y ∧ X*u=(u-D)^2 ∧ u ∣ D^2 ∧ (219:B) ∣ u-151) := by
  intro B _ _ _ _ hn e x y X Y D h
  have cop : IsCoprime (219 : B) X := by
    refine ⟨-15-106*x,106,?_⟩
    dsimp [X]
    ring
  have nz : X ≠ 0 := fun f => hn (cop.isUnit_of_dvd' (dvd_refl _) (by rw [f]; exact dvd_zero _))
  have dv : X ∣ Y := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (n := 2) (by decide)).mp
    exact ⟨Y+D*X,by rw [h]; ring⟩
  obtain ⟨t, ht⟩ := dv
  have he : X*(D+t) = t^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    rw [ht] at h
    linear_combination -h
  have hh : (219:B) ∣ t-76 := by
    apply cop.dvd_of_dvd_mul_left
    refine ⟨y-76*x-10, ?_⟩
    rw [mul_sub,← ht]
    dsimp [X,Y]
    ring
  have hd : (219:B) ∣ D-75 := by
    suffices h : ∀ i : ℕ, (219:B) ∣ 2*3^(12*(i+1))-75 from h e
    intro i
    induction i with
    | zero => exact ⟨4853,by norm_num⟩
    | succ i ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨3^12*z+182000,?_⟩
      rw [Nat.mul_add 12 (i+1) 1, pow_add, Nat.mul_one]
      linear_combination (3: B)^12 * hz
  refine ⟨D+t, ⟨by rw [add_sub_cancel_left,← ht],by rw [add_sub_cancel_left];exact he,?_,?_⟩,?_⟩
  · refine ⟨X+D-t,?_⟩
    linear_combination -he
  · convert dvd_add hd hh using 1
    ring
  · rintro u ⟨hu,_⟩
    have z := mul_left_cancel₀ nz (hu.trans ht)
    rw [← z]
    ring
