import Mathlib
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.M35Bezout

namespace X35

private lemma primitive {p : ℕ} [NeZero p] (hp : p ≠ 1) (z : ℚ) :
    (z.num : ZMod p) ≠ 0 ∨ ((z.den:ℤ) : ZMod p) ≠ 0 := by
  by_contra! h
  have hd : (p:ℤ) ∣ z.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1
  have he : (p:ℤ) ∣ (z.den:ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2
  have hu := (Rat.isCoprime_num_den z).isUnit_of_dvd' hd he
  rw [Int.isUnit_iff] at hu
  omega

private lemma quadMod : ∀ m n : ZMod 2, m ≠ 0 ∨ n ≠ 0 → m^2+3*m*n-n^2 ≠ 0 := by
  decide

theorem quad_nonzero (z : ℚ) : z^2+3*z-1 ≠ 0 := by
  intro h
  have hz : z = (z.num:ℚ) / ((z.den:ℤ):ℚ) := by simpa using z.num_div_den.symm
  have hn : ((z.den:ℤ):ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
  have e : z.num^2+3*z.num*(z.den:ℤ)-(z.den:ℤ)^2 = 0 := by
    rw [hz] at h
    field_simp at h
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    linear_combination h
  apply quadMod _ _ (primitive (p:=2) (by decide) z)
  simpa only [Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_zero]
    using congrArg (fun a : ℤ => (a:ZMod 2)) e

set_option maxHeartbeats 2500000 in
private lemma denMod : ∀ m n : ZMod 13, m ≠ 0 ∨ n ≠ 0 →
    (m^2+5*m*n+n^2) *
    (m^4+14*m^3*n+63*m^2*n^2+70*m*n^3-7*n^4) *
    (m^5+26*m^4*n+267*m^3*n^2+1338*m^2*n^3+3233*m*n^4+3072*n^5) ≠ 0 := by
  decide

private lemma obstruction_nonzero (z : ℚ) : obstruction z ≠ 0 := by
  intro h
  have hz : z = (z.num:ℚ) / ((z.den:ℤ):ℚ) := by simpa using z.num_div_den.symm
  have hn : ((z.den:ℤ):ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
  have h' : (z^2+5*z+1)*(z^4+14*z^3+63*z^2+70*z-7)*
      (z^5+26*z^4+267*z^3+1338*z^2+3233*z+3072) = 0 := by
    simp only [obstruction,mul_eq_zero] at h
    simp only [mul_eq_zero]
    rcases h with (h₁|h₂)|h₃
    · exact Or.inl (Or.inl (eq_zero_of_pow_eq_zero h₁))
    · exact Or.inl (Or.inr (eq_zero_of_pow_eq_zero h₂))
    · exact Or.inr h₃
  let m := z.num
  let n := (z.den:ℤ)
  have e : (m^2+5*m*n+n^2) *
      (m^4+14*m^3*n+63*m^2*n^2+70*m*n^3-7*n^4) *
      (m^5+26*m^4*n+267*m^3*n^2+1338*m^2*n^3+3233*m*n^4+3072*n^5) = 0 := by
    have hm : z = (m:ℚ)/(n:ℚ) := hz
    have nn : (n:ℚ) ≠ 0 := hn
    rw [hm] at h'
    field_simp at h'
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    linear_combination h'
  apply denMod _ _ (primitive (p:=13) (by decide) z)
  simpa only [m,n,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_zero]
    using congrArg (fun a : ℤ => (a:ZMod 13)) e

theorem den_nonzero {a b : ℚ}
    (h : (a^2+10*a+5)^3*b = a*(b^2+13*b+49)*(b^2+5*b+1)^3) : den a b ≠ 0 := by
  intro e
  apply obstruction_nonzero b
  rw [bezout a b,h,sub_self,e,mul_zero,mul_zero,add_zero]

end X35
