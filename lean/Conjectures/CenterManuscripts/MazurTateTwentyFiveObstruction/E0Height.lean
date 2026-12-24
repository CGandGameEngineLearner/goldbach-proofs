import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.E0Basic

namespace M25.E0

lemma five : ¬ IsSquare (5:ℚ) := by decide +kernel

lemma positive_quad {u : ℚ} (h : pt u) : 0 < u^2-5*u+5 := by
  obtain ⟨hu,v,hv⟩ := h
  have hk : 0 ≤ u^2-5*u+5 := nonneg_of_mul_nonneg_right (hv ▸ sq_nonneg v) hu
  by_contra! e
  apply five
  exact ⟨2*u-5,by linear_combination -4*le_antisymm e hk⟩

lemma outside {u : ℚ} (h : pt u) : 2*u < 3 ∨ 7 < 2*u := by
  have := positive_quad h
  by_contra! e
  nlinarith [mul_nonneg (sub_nonneg.mpr e.1) (sub_nonneg.mpr e.2)]

lemma numerator_lb {u : ℚ} (h : pt u) :
    ht u ^ 4 ≤ 4*(u.num^2-5*(u.den:ℤ)^2)^2 := by
  let m := u.num
  let n := (u.den:ℤ)
  have hm : 0 < m := nump h.1
  have hn : 0 < n := denp u
  have hmn : 2*m ≤ 3*n ∨ 7*n ≤ 2*m := by
    have e : u=(m:ℚ)/n := fraction u
    rcases outside h with hl|hr
    · rw [e,←mul_div_assoc,div_lt_iff₀ (by positivity)] at hl
      left; exact_mod_cast hl.le
    · rw [e,←mul_div_assoc,lt_div_iff₀ (by positivity)] at hr
      right; exact_mod_cast hr.le
  change max m n ^ 4 ≤ 4*(m^2-5*n^2)^2
  rcases hmn with hl|hr
  · have hh : (max m n)^2 ≤ 2*(5*n^2-m^2) := by
      have h' := pow_le_pow_left₀ (show 0 ≤ 2*m by omega) hl 2
      rcases max_choice m n with e|e <;> rw [e] <;> nlinarith [sq_nonneg n]
    have h' := pow_le_pow_left₀ (sq_nonneg _) hh 2
    linear_combination h'
  · have hh : (max m n)^2 ≤ 2*(m^2-5*n^2) := by
      have h' := pow_le_pow_left₀ (show 0 ≤ 7*n by omega) hr 2
      rw [max_eq_left (by omega : n ≤ m)]
      nlinarith [sq_nonneg n]
    have h' := pow_le_pow_left₀ (sq_nonneg _) hh 2
    linear_combination h'

/- Homogeneous Bézout identities for the two entries of the doubling map. -/
lemma common {m n k : ℤ} (hc : IsCoprime m n)
    (hm : k ∣ (m^2-5*n^2)^2) (hn : k ∣ 4*m*n*(m^2-5*m*n+5*n^2)) : k ∣ 500 := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hn
  have h1 : k ∣ 500*n^7 := by
    refine ⟨a*(n*(-12*m^2+40*m*n+20*n^2))+b*(3*m^3+5*m^2*n-25*m*n^2-50*n^3),?_⟩
    linear_combination (n*(-12*m^2+40*m*n+20*n^2))*ha + (3*m^3+5*m^2*n-25*m*n^2-50*n^3)*hb
  have h2 : k ∣ 4*m^7 := by
    refine ⟨a*(m*(-60*n^2+40*n*m+4*m^2))+b*(75*n^3+25*n^2*m-25*n*m^2-10*m^3),?_⟩
    linear_combination (m*(-60*n^2+40*n*m+4*m^2))*ha + (75*n^3+25*n^2*m-25*n*m^2-10*m^3)*hb
  obtain ⟨r,s,he⟩ := (hc.pow : IsCoprime (m^7) (n^7))
  obtain ⟨v,hv⟩ := h1
  obtain ⟨w,hw⟩ := h2
  exact ⟨s*v+125*r*w,by linear_combination s*hv+125*r*hw-500*he⟩

lemma height_double {u : ℚ} (h : pt u) (hd : 0 < dbl u) :
    ht u^4 ≤ 2000 * ht (dbl u) := by
  let m := u.num
  let n := (u.den:ℤ)
  let M := (m^2-5*n^2)^2
  let D := 4*m*n*(m^2-5*m*n+5*n^2)
  let v := dbl u
  have hn : 0 < n := denp u
  have eu : u=(m:ℚ)/n := fraction u
  have he : v=(M:ℚ)/D := by
    unfold v dbl M D
    rw [eu]
    push_cast
    field_simp
  have hm : 0 < m := nump h.1
  have hp : 0 < m^2-5*m*n+5*n^2 := by
    have h' := positive_quad h
    rw [eu] at h'
    field_simp at h'
    have e : (0:ℚ) < (m:ℚ)^2-5*m*n+5*(n:ℚ)^2 := by linear_combination h'
    exact_mod_cast e
  have hD : 0 < D := by unfold D; positivity
  have hEq : v.num * D = (v.den:ℤ)*M := by
    have hq := (fraction v).symm.trans he
    rw [div_eq_div_iff (denNZ _) (by positivity),mul_comm (M:ℚ)] at hq
    exact_mod_cast hq
  obtain ⟨k,hk⟩ := (numDen v).symm.dvd_of_dvd_mul_left (z:=D) ⟨M,hEq⟩
  have hk' : M = v.num*k := by
    apply mul_left_cancel₀ (denp v).ne'
    rw [←hEq,hk]
    ring
  have hb : k ≤ 500 := Int.le_of_dvd (by decide) (common (numDen u)
    ⟨v.num,by change M = _;rw [hk',mul_comm]⟩ ⟨(v.den:ℤ),by change D = _;rw [hk,mul_comm]⟩)
  apply (numerator_lb h).trans
  change 4*M ≤ 2000 * ht v
  rw [hk']
  have hv : 0 < v.num := nump hd
  have hv' : v.num ≤ ht v := le_max_left _ _
  nlinarith

lemma ht_branch {u : ℚ} (hu : 0 < u) :
    (5/u).den ≤ u.num.natAbs := by
  have e : (5/u).num * u.num = ((5/u).den : ℤ) * (5*(u.den:ℤ)) := by
    have er : ((5/u).num:ℚ) * (u.num:ℚ) = ((5/u).den:ℚ) * (5 * (u.den:ℚ)) := by
      rw [← (5/u).den_mul_eq_num,← u.den_mul_eq_num]
      field_simp
    exact_mod_cast er
  have hl := Int.le_of_dvd (nump hu) ((numDen (5/u)).symm.dvd_of_dvd_mul_left ⟨_,e⟩)
  omega

end M25.E0
