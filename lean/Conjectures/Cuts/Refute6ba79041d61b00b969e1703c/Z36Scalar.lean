import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z35Agree

section PartScalar
noncomputable section
namespace Shape
open PowerSeries Finset
open scoped Classical
variable {P Q : PS} {a B D : ℝ} {m n : ℕ}

def scalar (x : ℝ) : PS := C (val x)
def unitMon (m n : ℕ) : PS := mon m (atom (Real.log n))
def lineP (m n : ℕ) (x : ℝ) : PS := mon m (letter n x)
def invP (P : PS) := ex (-lg P)
def radius (m : ℕ) := disc thetaA ^ m
lemma radius_pos (m : ℕ) : 0 < radius m := pow_pos (disc_pos _) _
lemma radius_eq (m : ℕ) : radius m = Real.exp (-thetaA * m) := by
  rw [radius,disc,←Real.exp_nat_mul,mul_comm]
lemma radius_small (hm : 10^34 ≤ (m:ℝ)) : radius m ≤ 1/24 := by
  rw [radius_eq,neg_mul,Real.exp_neg,←one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact (by unfold thetaA chip;linarith : 24 ≤ thetaA*(m:ℝ)+1).trans (Real.add_one_le_exp _)
lemma big_ne (h : 10^34 ≤ (m:ℝ)) : m ≠ 0 := by intro he;subst m;norm_num at h

@[simp] lemma scalar_zero : scalar 0 = 0 := by
  rw [scalar,show val 0 = 0 by ext t : 1;simp [val],map_zero]
@[simp] lemma scalar_one : scalar 1 = 1 := by
  rw [scalar,show val 1 = 1 by ext t : 1;simp [val],map_one]
lemma scalar_add (x y : ℝ) : scalar (x+y) = scalar x + scalar y := by
  simp only [scalar,←map_add];congr 1;ext t : 1;simp [val]
lemma scalar_sub (x y : ℝ) : scalar (x-y) = scalar x - scalar y := by
  simp only [scalar,←map_sub];congr 1;ext t : 1;simp [val]
lemma scalar_mul (x y : ℝ) : scalar (x*y) = scalar x * scalar y := by
  simp only [scalar,←map_mul];congr 1;ext t : 1;simp [val]
lemma scalar_neg (x : ℝ) : scalar (-x) = -scalar x := by
  simpa using scalar_sub 0 x
lemma lineP_eq (m n : ℕ) (x : ℝ) : lineP m n x = scalar x * unitMon m n := by
  rw [lineP,letter,scalar,unitMon,mon,mon,map_mul,mul_assoc]
lemma clear_unit (hm : m ≠ 0) (n : ℕ) : constantCoeff (unitMon m n) = 0 := mon_const hm _
lemma clear_line (hm : m ≠ 0) (n : ℕ) (x : ℝ) : constantCoeff (lineP m n x) = 0 := mon_const hm _
lemma invP_cancel (h : constantCoeff P = 0) : (1+P) * invP P = 1 := by
  rw [invP,←ex_log h,ex_cancel (lg_const h)]
lemma invP_unique (h : constantCoeff P = 0) (he : (1+P)*Q = 1) : Q = invP P := by
  calc
    _ = ((1+P)*invP P)*Q := by rw [invP_cancel h,one_mul]
    _ = ((1+P)*Q)*invP P := by ring
    _ = _ := by rw [he,one_mul]
lemma exp_minus (h : constantCoeff P = 0) (g : constantCoeff Q = 0) :
    ex P * ex (Q-P) = ex Q := by
  rw [←ex_add h (by rw [map_sub,g,h,sub_zero]),add_sub_cancel]

namespace Limited
lemma scalar (a x : ℝ) : Limited a |x| (Shape.scalar x) := by
  have he : Encl ((0:ℕ):ℝ) (top 0) |x| (val x) := by simpa [top] using encl_val x
  simpa [Shape.scalar,Shape.mon] using Limited.mon a he
lemma unit (hl : (m:ℝ) ≤ Real.log n) (hh : Real.log n ≤ top m) :
    Limited thetaA (radius m) (unitMon m n) := by
  simpa [unitMon,radius] using Limited.mon thetaA ((encl_atom (Real.log n)).mono hl hh le_rfl)
lemma line (hl : (m:ℝ) ≤ Real.log n) (hh : Real.log n ≤ top m) (x : ℝ) :
    Limited thetaA (radius m * |x|) (lineP m n x) :=
  Limited.mon thetaA (letter_encl hl hh x)
lemma pow (h : Limited a B P) (j : ℕ) : Limited a (B^j) (P^j) :=
  ⟨h.covered.pow _,fun M => (gn_pow M a h.covered j).trans
    (pow_le_pow_left₀ (gn_nn ..) (h.bound M) j)⟩
lemma logdiff (h : Limited a B P) (hz : constantCoeff P = 0) (hh : B ≤ 1/2) :
    Limited a (2*B^2) (Shape.lg P-P) :=
  ⟨(h.covered.lg hz).sub h.covered, fun _ => (gn_lg_sub h.covered hz
    ((h.bound _).trans hh)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (gn_nn ..) (h.bound _) _) (by norm_num))⟩
lemma inverse (h : Limited a B P) (hz : constantCoeff P = 0) (hh : B ≤ 1/2) :
    Limited a 3 (invP P) := by
  apply ((h.lg hz hh).neg.ex (by rw [map_neg,lg_const hz,neg_zero])).mono
  exact (Real.exp_le_exp.mpr (show 2*B ≤ 1 by linarith)).trans (by linarith [Real.exp_one_lt_d9])
end Limited
end Shape
end
end PartScalar

section PartMismatch
noncomputable section
namespace Shape
open PowerSeries
open scoped Classical
variable {P Q : PS} {x y : ℝ}

def mismatch (P Q : PS) := lg (Q * invP P) - Q
lemma mismatch_clear (P : PS) (hq : constantCoeff Q = 0) :
    constantCoeff (mismatch P Q) = 0 := by
  rw [mismatch,map_sub,lg_const (by rw [map_mul,hq,zero_mul]),hq,sub_zero]

lemma mismatch_id (hp : constantCoeff P = 0) (hq : constantCoeff Q = 0) :
    (1+P)*ex Q*ex (mismatch P Q) = 1+P+Q := by
  have hz : constantCoeff (Q*invP P) = 0 := by rw [map_mul,hq,zero_mul]
  rw [mismatch,mul_assoc,exp_minus hq (lg_const hz),ex_log hz,mul_add,mul_one,
    mul_left_comm,invP_cancel hp,mul_one]

lemma mismatch_norm (hp : constantCoeff P = 0) (hq : constantCoeff Q = 0)
    (hx : Limited thetaA x P) (hy : Limited thetaA y Q) (hu : x ≤ 1/2) (hv : y ≤ 1/6) :
    Limited thetaA (18*y^2+3*x*y) (mismatch P Q) := by
  let R := Q * invP P
  have hz : constantCoeff R = 0 := by rw [show R = _ from rfl,map_mul,hq,zero_mul]
  have hr : Limited thetaA (y*3) R := hy.mul (hx.inverse hp hu)
  have he : (1+P)*R = Q := by
    rw [show R = Q*invP P from rfl,mul_left_comm,invP_cancel hp,mul_one]
  have he' : mismatch P Q = (lg R - R) - P*R := by
    change lg R - Q = _
    linear_combination he
  rw [he']
  exact ((hr.logdiff hz (by linarith)).sub (hx.mul hr)).mono (by linarith)

def higher (P : PS) := -(lg (-(P^2)) - -(P^2))
lemma higher_clear (hp : constantCoeff P = 0) : constantCoeff (higher P) = 0 := by
  have hh : constantCoeff (-(P^2)) = 0 := by simp [hp]
  rw [higher,map_neg,map_sub,lg_const hh,hh,sub_zero,neg_zero]

lemma higher_id (hp : constantCoeff P = 0) :
    (1+P)*ex (P^2)*ex (higher P) = invP (-P) := by
  have hz : constantCoeff (P^2) = 0 := by simp [hp]
  have hh : constantCoeff (-(P^2)) = 0 := by simp [hp]
  have he : (P^2) + higher P = -lg (-(P^2)) := by unfold higher;ring
  apply invP_unique (by rw [map_neg,hp,neg_zero])
  rw [mul_assoc (1+P),←ex_add hz (higher_clear hp),he,←mul_assoc,
    show (1 + -P)*(1+P) = 1 + -(P^2) by ring]
  exact invP_cancel hh

lemma higher_norm (hp : constantCoeff P = 0) (hx : Limited thetaA x P) (hu : x ≤ 1/2) :
    Limited thetaA (2*x^4) (higher P) := by
  have hz : constantCoeff (-(P^2)) = 0 := by simp [hp]
  exact (((hx.pow 2).neg.logdiff hz (by nlinarith [hx.nn])).neg).mono (le_of_eq (by ring))

end Shape
end
end PartMismatch
