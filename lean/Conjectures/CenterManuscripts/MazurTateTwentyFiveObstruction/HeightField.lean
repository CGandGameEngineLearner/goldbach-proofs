import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.QuinticForm

/- Elementary facts about the four conjugate factors used in the height estimate.
   The choice of pairs of square roots is motivated by Chang Liu, Perfect Powers
   in Homogeneous Prime Cyclotomic Forms, sections 9 and 10, version 1,
   https://hexagonmath.org/pdf/2612.06079v1. -/

namespace M25.Height

variable {x y : ℤ}

lemma lower (x y : ℤ) : x^4 ≤ 2 * form x y := by
  unfold form
  linarith only [sq_nonneg (x^2 - x*y),sq_nonneg (x*y - y^2),sq_nonneg (y^2)]

lemma form_pos (h : |y| < |x|) : 0 < form x y := by
  have hx : x ≠ 0 := abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) h)
  have h4 : 0 < x^4 := by positivity
  linarith only [lower x y,h4]

lemma vtwo (hc : IsCoprime x y) : padicValInt 2 (form x y) = 0 := by
  apply padicValInt.eq_zero_iff.mpr
  right
  right
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h : ∀ a b : ZMod 2, a^4-a^3*b+a^2*b^2-a*b^3+b^4 = 0 → a=0 ∧ b=0 := by
    decide
  unfold form
  push_cast
  intro he
  obtain ⟨ha,hb⟩ := h _ _ he
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
  have hu := hc.isRelPrime ha hb
  norm_num [Int.isUnit_iff] at hu

lemma vfive (hc : IsCoprime x y) : padicValInt 5 (form x y) ≤ 1 := by
  by_contra! h
  rw [padicValInt.of_ne_one_ne_zero] at h
  have hd : (5:ℤ)^2 ∣ form x y :=
    (pow_dvd_pow _ (show 2 ≤ multiplicity ((5:ℕ):ℤ) (form x y) from h)).trans
      (pow_multiplicity_dvd _ _)
  have hv : (5:ℤ) ∣ form x y := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd
  have hj : ∀ a b : ZMod 5, a^4-a^3*b+a^2*b^2-a*b^3+b^4 = 0 → a+b=0 := by
    decide
  have he : ((x:ZMod 5)+y) = 0 := by
    apply hj
    have h5 : ((form x y):ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv
    unfold form at h5
    push_cast at h5
    exact h5
  rw [← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨r,hr⟩ := he
  have hr' : x = 5*r-y := by omega
  have hd' : (5:ℤ)^2 ∣ form x y - 5*y^4 := by
    refine ⟨25*r^4-25*r^3*y+10*r^2*y^2-2*r*y^3,?_⟩
    unfold form
    rw [hr']
    ring
  have hy : (5:ℤ)^2 ∣ 5*y^4 := by
    simpa only [sub_sub_cancel] using dvd_sub hd hd'
  rw [sq] at hy
  have hpy : (5:ℤ) ∣ y := (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow
    ((mul_dvd_mul_iff_left (by norm_num : (5:ℤ) ≠ 0)).mp hy)
  have hpx : (5:ℤ) ∣ x := by
    rw [hr']
    exact dvd_sub (dvd_mul_right _ _) hpy
  have hu := hc.isRelPrime hpx hpy
  norm_num [Int.isUnit_iff] at hu

section Algebra

variable {K : Type*} [Field K] {t : K}

def atom (x y : ℤ) (t : K) : K := x + y*t

lemma cycl (ht : IsPrimitiveRoot t 5) : t^4+t^3+t^2+t+1 = 0 := by
  have h := ht.geom_sum_eq_zero (by decide : 1 < 5)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
  linear_combination h

lemma prod (ht : IsPrimitiveRoot t 5) (x y : ℤ) :
    atom x y t * atom x y (t^2) * atom x y (t^3) * atom x y (t^4) = (form x y : K) := by
  have h14 : atom x y t * atom x y (t^4) = (x:K)^2 + (t+t^4)*x*y + (y:K)^2 := by
    unfold atom
    linear_combination (y:K)^2 * ht.pow_eq_one
  have h23 : atom x y (t^2) * atom x y (t^3) = (x:K)^2 + (t^2+t^3)*x*y + (y:K)^2 := by
    unfold atom
    linear_combination (y:K)^2 * ht.pow_eq_one
  have hs : (t+t^4)+(t^2+t^3) = -1 := by linear_combination cycl ht
  have hm : (t+t^4)*(t^2+t^3) = -1 := by
    linear_combination cycl ht + (t + t^2)*ht.pow_eq_one
  rw [show atom x y t * atom x y (t^2) * atom x y (t^3) * atom x y (t^4) =
        (atom x y t * atom x y (t^4)) * (atom x y (t^2) * atom x y (t^3)) by ring,
      h14,h23]
  unfold form
  push_cast
  linear_combination (x:K)*y*((x:K)^2+(y:K)^2)*hs + (x:K)^2*y^2*hm

lemma atom_ne [CharZero K] (hf : 0 < form x y) (ht : IsPrimitiveRoot t 5) : atom x y t ≠ 0 := by
  intro h
  have h0 := prod ht x y
  rw [h,zero_mul,zero_mul,zero_mul] at h0
  exact hf.ne (by exact_mod_cast h0)

lemma one_add_ne (ht : IsPrimitiveRoot t 5) : 1+t ≠ 0 := by
  intro h
  have he : t = -1 := eq_neg_of_add_eq_zero_right h
  have ht' := cycl ht
  rw [he] at ht'
  norm_num at ht'

lemma pair_sq {u v : K}
    (hu : u^2 = (1+t)*atom x y (t^2)) (hv : v^2 = atom x y (t^3)) :
    u^2 - v^2 = t * atom x y t := by
  rw [hu,hv]
  unfold atom
  ring

end Algebra

end M25.Height
