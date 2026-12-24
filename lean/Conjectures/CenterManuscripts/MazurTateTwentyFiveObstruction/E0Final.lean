import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.E0Rise

namespace M25.E0

def slope (u : ℚ) : ℚ := u / Rat.sqrt (u*(u^2-5*u+5))

def Forbidden (u : ℚ) : Prop :=
  let r := slope u
  5*r^2 < 1 →
    ¬ IsSquare r.num ∧ ¬ IsSquare (2*r.num) ∧
      ¬ IsSquare (5*r.num) ∧ ¬ IsSquare (10*r.num)

instance (u : ℚ) : Decidable (Forbidden u) := by
  unfold Forbidden
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem forbidden : ∀ u ∈ window 23, Forbidden u := by
  decide +kernel

lemma slope_abs {u v : ℚ} (hu : 0 < u) (hv : v^2=u*(u^2-5*u+5)) :
    slope u = |u/v| := by
  rw [slope,←hv,sq v,Rat.sqrt_eq,abs_div,abs_of_pos hu]

lemma norm_slope {u v : ℚ} (hu : 0 < u) (hv : v^2=u*(u^2-5*u+5)) :
    slope (normed u) = |u/v| := by
  unfold normed
  rcases min_choice u (5/u) with e|e
  · rw [e,slope_abs hu hv]
  have h : (5*v/u^2)^2=(5/u)*((5/u)^2-5*(5/u)+5) := by
    field_simp
    linear_combination hv
  rw [e,slope_abs (by positivity) h]
  congr 1
  field_simp

lemma recover {r : ℚ} {a b : ℤ} (ha : 0 < a)
    (e : r=(|b|:ℤ)/(a:ℚ)) (hd : Int.gcd a b ∣ 2) :
    |b|=r.num ∨ |b|=2*r.num := by
  have h : r.num * a = (r.den:ℤ) * |b| := by
    have he := (fraction r).symm.trans e
    rw [div_eq_div_iff (denNZ _) (by positivity),mul_comm ((|b|:ℤ):ℚ)] at he
    exact_mod_cast he
  obtain ⟨k,hk⟩ := (numDen r).symm.dvd_of_dvd_mul_left (z:=a) ⟨|b|,h⟩
  have hk' : |b| = r.num*k := by
    apply mul_left_cancel₀ (denp r).ne'
    rw [← h,hk]
    ring
  have hka : k ∣ a := ⟨r.den,by rw [hk,mul_comm]⟩
  have hkb : k ∣ b := by
    have hkb' : k ∣ |b| := ⟨r.num,by rw [hk',mul_comm]⟩
    rcases le_total 0 b with e|e
    · rwa [abs_of_nonneg e] at hkb'
    · rwa [abs_of_nonpos e,dvd_neg] at hkb' 
  have hk0 : 0 < k := pos_of_mul_pos_right (hk ▸ ha : 0 < (r.den:ℤ)*k) (denp r).le
  have hg : k.natAbs ∣ Int.gcd a b := by
    rw [Int.gcd_eq_natAbs]
    exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hka) (Int.natAbs_dvd_natAbs.mpr hkb)
  have hp : k.natAbs ≤ 2 := Nat.le_of_dvd (by decide) (hg.trans hd)
  rcases (show k=1 ∨ k=2 by omega) with hk|hk
  · exact .inl (by rw [hk',hk,mul_one])
  · exact .inr (by rw [hk',hk,mul_comm])

lemma exclude {u v : ℚ} {a b : ℤ} (ha : 0 < a) (_hb : b ≠ 0)
    (hab : 5*b^2<a^2) (hd : Int.gcd a b ∣ 2)
    (hs : IsSquare |b| ∨ IsSquare (5*|b|))
    (hu : 0<u) (hv : v^2=u*(u^2-5*u+5)) (he : u/v=(b:ℚ)/a)
    (hh : ht u ≤ 2^224) : False := by
  have hf := forbidden _ (cover224 _ ⟨hu,v,hv⟩ hh)
  let r := slope (normed u)
  have er : r = ((|b|:ℤ):ℚ)/a := by
    rw [show r=slope (normed u) by rfl,norm_slope hu hv,he,abs_div,
        abs_of_pos (by exact_mod_cast ha : 0 < (a:ℚ)),Int.cast_abs]
  have hr : 5*r^2 < 1 := by
    rw [er,div_pow,← Int.cast_pow,sq_abs]
    field_simp
    exact_mod_cast hab
  obtain ⟨h1,h2,h5,h10⟩ := hf hr
  rcases recover ha er hd with e|e
  · rw [e] at hs
    exact hs.elim h1 h5
  · rw [e,show (5:ℤ)*(2*r.num)=10*r.num by ring] at hs
    exact hs.elim h2 h10

set_option maxRecDepth 10000 in
lemma log_bound {a : ℤ} (ha : 0 < a) (hl : Real.log (a:ℝ) < 74) :
    10*a^2 ≤ 2^224 := by
  have hp : (a:ℝ)<(2:ℝ)^107 := by
    apply (Real.log_lt_log_iff (show (0:ℝ)<a by exact_mod_cast ha)
      (show 0 < (2:ℝ)^107 by positivity)).mp
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have ha' : a ≤ (2:ℤ)^107 := by exact_mod_cast hp.le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ha' 2) (by decide : (0:ℤ) ≤ 10)).trans
    (by norm_num)

lemma lift {a b s : ℤ} (ha : 0 < a) (hb : b ≠ 0) (hab : 5*b^2 < a^2)
    (hs : s^2 = a^4+10*a^2*b^2+5*b^4)
    (hl : Real.log (a:ℝ) < 74) :
    ∃ u v : ℚ, 0 < u ∧ v^2=u*(u^2-5*u+5) ∧ u/v=(b:ℚ)/a ∧ ht u ≤ 2^224 := by
  let m := |s|+a^2+5*b^2
  let n := 2*b^2
  have hb2 : 0 < b^2 := sq_pos_of_ne_zero hb
  have hm : 0 < m := by unfold m; positivity
  have hn : 0 < n := by unfold n; positivity
  have hsu : |s| ≤ 4*a^2 := by
    have hsq : s^2 ≤ (4*a^2)^2 := by
      rw [hs]
      nlinarith [sq_nonneg (a^2-b^2),mul_le_mul_of_nonneg_right hab.le hb2.le,
        mul_le_mul_of_nonneg_right hab.le (sq_nonneg a),sq_nonneg (b^2)]
    exact (sq_le_sq.mp hsq).trans (le_of_eq (abs_of_nonneg (by positivity)))
  have hmn : max m n ≤ 10*a^2 := by
    unfold m n
    rw [max_le_iff]
    constructor <;> linarith
  let u := (m:ℚ)/n
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u,u*a/b,hu,?_,by field_simp,(htUpper hm hn rfl).trans (hmn.trans (log_bound ha hl))⟩
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hm' : (m:ℚ)^2 - 2*(m:ℚ)*((a:ℚ)^2+5*(b:ℚ)^2) + 20*(b:ℚ)^4 = 0 := by
    have hmz : m^2 - 2*m*(a^2+5*b^2) + 20*b^4 = 0 := by
      unfold m
      linear_combination hs + sq_abs s
    exact_mod_cast hmz
  have he : u*(a:ℚ)^2 = (b:ℚ)^2*(u^2-5*u+5) := by
    unfold u n
    push_cast
    field_simp
    linear_combination -hm'
  field_simp
  linear_combination he

end M25.E0

namespace M25

theorem exclude_quartic (a b : ℤ) (ha : 0 < a) (hb : b ≠ 0)
    (hab : 5*b^2 < a^2) (hd : Int.gcd a b ∣ 2)
    (_ht : ∃ z : ℤ, Odd z ∧ a^2 - 5*b^2 = 4*z)
    (hl : Real.log (a:ℝ) < 74)
    (hs : IsSquare (a^4+10*a^2*b^2+5*b^4))
    (hv : IsSquare (|b| : ℤ) ∨ IsSquare (5*|b| : ℤ)) : False := by
  obtain ⟨s,hs⟩ := hs
  rw [←sq] at hs
  obtain ⟨u,v,hu,he,hq,hh⟩ := E0.lift ha hb hab hs.symm hl
  exact E0.exclude ha hb hab hd hv hu he hq hh

end M25
