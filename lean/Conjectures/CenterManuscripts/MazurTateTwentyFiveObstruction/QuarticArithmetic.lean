import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.E0Final
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.IntegerForm

namespace M25.Cyclo.QuarticStep

def q (a b : ℤ) : ℤ := a^4+10*a^2*b^2+5*b^4

def m (a b : ℤ) : ℤ := a^5+50*a^3*b^2+125*a*b^4

def n (a b : ℤ) : ℤ := 5*b*q a b

def Lin (x y s t : ℤ) : Prop :=
    (32*(2*x^2-x*y+2*y^2)=3*s+5*t ∧ 32*(x*y)=s+3*t) ∨
    (32*(2*x^2-x*y+2*y^2)=5*s-5*t ∧ 32*(x*y)= -s+5*t)

lemma separate {x y s t : ℤ} (h : Lin x y s t) :
    (s=16*(3*x^2-4*x*y+3*y^2) ∧ 16*(x-y)^2= -t) ∨
    (s=16*(x^2+y^2) ∧ 16*(x+y)^2=5*t) := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    constructor
    · apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
      linear_combination 5*h₂-3*h₁
    · apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
      linear_combination h₁-3*h₂
  · right
    constructor
    · apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
      linear_combination -h₁-h₂
    · apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
      linear_combination h₁+5*h₂

lemma height {x y a b : ℤ} (hxy : |y| < |x|) (hl : Real.log |(x:ℝ)| < 180)
    (h : Lin x y (m a b) (n a b)) : 0<a ∧ Real.log (a:ℝ)<74 := by
  have hx : x ≠ 0 := by intro e;rw [e,abs_zero] at hxy;exact (abs_nonneg _).not_gt hxy
  have hxs : 0 < x^2 := sq_pos_of_ne_zero hx
  have hy : y^2 < x^2 := sq_lt_sq.mpr hxy
  have hm : 0 < m a b ∧ m a b ≤ 160*x^2 := by
    rcases separate h with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;>
      constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y),sq_nonneg y]
  have ha : 0<a := by
    have e : m a b = a*(a^4+50*a^2*b^2+125*b^4) := by unfold m;ring
    rw [e] at hm
    exact pos_of_mul_pos_left hm.1 (by positivity)
  have hM : a^5 ≤ 160*x^2 := by
    apply le_trans _ hm.2
    unfold m
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hx' : (x:ℝ) ≠ 0 := by exact_mod_cast hx
  have hp : (a:ℝ)^5 ≤ 160*|(x:ℝ)|^2 := by rw [sq_abs];exact_mod_cast hM
  have el := Real.log_le_log (show (0:ℝ)<(a:ℝ)^5 by positivity) hp
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at el
  have e2 := Real.log_le_log (by norm_num : (0:ℝ)<160) (by norm_num : (160:ℝ)≤2^8)
  rw [Real.log_pow] at e2
  norm_num at el e2 hl
  exact ⟨ha,by linarith [Real.log_two_lt_d9]⟩

lemma secondNonzero {x y a b : ℤ} (hxy : |y| < |x|)
    (h : Lin x y (m a b) (n a b)) : b ≠ 0 := by
  intro e
  have tn : n a b=0 := by simp [n,e]
  have hlt : y^2 < x^2 := sq_lt_sq.mpr hxy
  rcases separate h with ⟨_,h'⟩|⟨_,h'⟩
  · rw [tn,neg_zero] at h'
    have hxy' : x=y := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h').resolve_left (by decide)))
    rw [hxy'] at hlt;exact lt_irrefl _ hlt
  · rw [tn,mul_zero] at h'
    have hxy' : x= -y := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h').resolve_left (by decide)))
    rw [hxy',neg_sq] at hlt;exact lt_irrefl _ hlt

/- Homogeneity makes a common factor d of a,b contribute d⁵ to both
   equations. Coprimality of xy and x²+y² leaves only d⁵ dividing 64. -/
lemma gcdBound {x y a b : ℤ} (hxy : IsCoprime x y)
    (h : Lin x y (m a b) (n a b)) : Int.gcd a b ∣ 2 := by
  let d : ℤ := Int.gcd a b
  obtain ⟨u,eu⟩ : d ∣ a := Int.gcd_dvd_left a b
  obtain ⟨v,ev⟩ : d ∣ b := Int.gcd_dvd_right a b
  have hm : m a b = d^5*m u v := by unfold m;rw [eu,ev];ring
  have hn : n a b = d^5*n u v := by unfold n q;rw [eu,ev];ring
  have he : d^5 ∣ 32*(2*x^2-x*y+2*y^2) ∧ d^5 ∣ 32*(x*y) := by
    rw [hm,hn] at h
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    · exact ⟨⟨3*m u v+5*n u v,by ring⟩,⟨m u v+3*n u v,by ring⟩⟩
    · exact ⟨⟨5*m u v-5*n u v,by ring⟩,⟨-m u v+5*n u v,by ring⟩⟩
  have e₁ : d^5 ∣ 64*(x^2+y^2) := by
    rw [show 64*(x^2+y^2)=32*(2*x^2-x*y+2*y^2)+32*(x*y) by ring]
    exact dvd_add he.1 he.2
  have e₂ : d^5 ∣ 64*(x*y) := by
    rw [show 64*(x*y)=2*(32*(x*y)) by ring]
    exact dvd_mul_of_dvd_right he.2 _
  have cp : IsCoprime (x*y) (x^2+y^2) := by
    apply IsCoprime.mul_left
    · rw [show x^2+y^2=y^2+x*x by ring]
      exact E0.coprimeAdd hxy.pow_right
    · rw [show x^2+y^2=x^2+y*y by ring]
      exact E0.coprimeAdd hxy.symm.pow_right
  obtain ⟨r,s,er⟩ := cp
  obtain ⟨k,hk⟩ := e₁
  obtain ⟨l,hl⟩ := e₂
  have hd : d^5 ∣ 64 := ⟨k*s+l*r,by linear_combination s*hk+r*hl-64*er⟩
  have hdn : Int.gcd a b ^5 ∣ 64 := by exact_mod_cast (show (Int.gcd a b:ℤ)^5 ∣ 64 from hd)
  have hle := Nat.le_of_dvd (by decide : (0:ℕ)<64) hdn
  have hpos : Int.gcd a b ≠ 0 := by intro h0;rw [h0] at hdn;norm_num at hdn
  have hlt : Int.gcd a b < 3 := by
    by_contra! hge
    have := Nat.pow_le_pow_left hge 5
    omega
  rcases (show Int.gcd a b = 1 ∨ Int.gcd a b = 2 by omega) with he|he <;> simp [he]

end M25.Cyclo.QuarticStep
