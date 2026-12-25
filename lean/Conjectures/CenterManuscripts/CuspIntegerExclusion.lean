import Mathlib

set_option maxHeartbeats 1200000 in
theorem Conjectures.CenterManuscripts.CuspIntegerExclusion : (
by
  classical
  exact ∀ e : ℕ, ∀ x y : ℤ, let X := 31+219*x; let Y := 166+219*y; Y^2 ≠ X^2*Y + 2*3^(12*(e+1))*X^3
) := by
  intro e x y
  let X := (31:ℤ)+219*x
  let Y := (166:ℤ)+219*y
  let D := (2:ℤ)*3^(12*(e+1))
  change Y^2 ≠ X^2*Y+D*X^3
  intro h
  have hx : X ≠ 0 := by unfold X; omega
  have dvd : X^2 ∣ Y^2 := ⟨Y+D*X, by linear_combination h⟩
  obtain ⟨t,ht⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dvd
  rw [ht] at h
  have rel : t^2 = X*(t+D) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination h
  have id : D^2 = (t+D)*(X+D-t) := by linear_combination rel
  have dt : 31*t + 219*(x*t) = 166+219*y := by
    unfold X Y at ht
    linear_combination -ht
  have dm : D % 73 = 2 := by
    have a : (3:ℤ)^12 ≡ 1 [ZMOD 73] := by decide
    have b := (Int.ModEq.refl (2:ℤ) (n:=73)).mul (a.pow (e+1))
    rw [one_pow, mul_one, ← pow_mul] at b
    exact b
  have dd : (3:ℤ) ∣ D := by
    apply dvd_mul_of_dvd_right
    exact dvd_pow_self _ (by omega : 12*(e+1) ≠ 0)
  obtain ⟨r,hr⟩ := dd
  obtain ⟨u,hu⟩ : (3:ℤ) ∣ (t+D)-1 := by
    exact ⟨r+55+73*y-73*(x*t)-10*t, by linear_combination dt + hr⟩
  have co : IsCoprime (t+D) (3:ℤ) := ⟨1,-u,by linarith⟩
  have h4 : (t+D) ∣ (4:ℤ) := by
    apply (co.pow_right (n:=12*(e+1)*2)).dvd_of_dvd_mul_right
    refine ⟨X+D-t,?_⟩
    rw [← id]
    unfold D
    rw [mul_pow,← pow_mul]
    norm_num
  have up := Int.le_of_dvd (by decide : (0:ℤ)<4) h4
  have lo := Int.le_of_dvd (by decide : (0:ℤ)<4) (neg_dvd.mpr h4)
  have zz : t = 3 + 73*(75+99*y-99*(x*t)-14*t) := by linear_combination 33*dt
  clear dt hr hu co hx h rel id ht
  omega
