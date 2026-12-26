import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger080
-- SPDX-License-Identifier: Apache-2.0

/- Ydelta -/
section
/- ButternutCost -/
section
namespace Linnik2.Butternut.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
variable {k : I → ℂ} {t : ℂ}

def signed (e f k : I → ℂ) (z w t : ℂ) :=
  mix e e z z+mix f f w w+mix k k t t + 2*mix e f z w+2*mix f k w t+2*mix k e t z

def delta (x y z : ℝ) := x^2+y^2+z^2+2*(x*y)+2*(y*z)+2*(z*x)

lemma delta_nn (x y z : ℝ) : 0 ≤ delta x y z := by
  unfold delta
  linarith only [sq_nonneg (x+y+z)]

end
end Linnik2.Butternut.Violet
end
/- ButternutSigned -/
section
namespace Linnik2.Butternut.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open scoped ComplexConjugate
variable {I : Type} [Fintype I]
variable {u v : I → Duo ℝ} {g : Array2 ℝ}
variable {e f : I → ℂ} {z w : ℂ}
open Linden (dot size double third)
variable {k : I → ℂ} {t : ℂ}

def flow (e f k : I → ℂ) (z w t : ℂ) :=
  352 * delta (size z^2) (size w^2) (size t^2) +
  2176 * (𝔼 i, delta (Linden.single z (e i-z)) (Linden.single w (f i-w)) (Linden.single t (k i-t))) +
  4104 * (𝔼 i, 𝔼 j, delta (double z (e i-z) (e j-z)) (double w (f i-w) (f j-w))
      (double t (k i-t) (k j-t))) +
  272 * (𝔼 i, 𝔼 j, 𝔼 l, delta (third z (e i-z) (e j-z) (e l-z))
      (third w (f i-w) (f j-w) (f l-w)) (third t (k i-t) (k j-t) (k l-t)))

lemma signed_eq : signed e f k z w t = flow e f k z w t := by
  unfold signed mix flow delta
  simp only [pow_two,expect_add_distrib,←mul_expect]
  ring

lemma flow_nn : 0 ≤ flow e f k z w t := by
  unfold flow
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (delta_nn _ _ _))
    (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => delta_nn _ _ _)))
    (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => expect_nonneg fun _ _ => delta_nn _ _ _)))
    (mul_nonneg (by norm_num) (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => delta_nn _ _ _))

end
end Linnik2.Butternut.Violet
end
/- ButternutBlock -/
section
namespace Linnik2.Butternut.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators
noncomputable section
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
open scoped ComplexConjugate
variable {Q n r l : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack

def factor (n Q : ℕ) [NeZero Q] (r a : ℕ) :=
  flow (letter n Q r a) (letter n Q (3*r) (lift r a 1)) (letter n Q (3*r) (lift r a 2))
    (oddOrbitLimit r a) (oddOrbitLimit (3*r) (lift r a 1)) (oddOrbitLimit (3*r) (lift r a 2))

def block (n Q : ℕ) [NeZero Q] (r : ℕ) :=
  (∑ a ∈ openNumerators r, factor n Q r a) / (r.totient:ℝ)^2

lemma block_nn (n Q : ℕ) [NeZero Q] (r : ℕ) : 0 ≤ block n Q r :=
  div_nonneg (sum_nonneg fun _ _ => flow_nn) (sq_nonneg _)

end
end Linnik2.Butternut.Violet
end
end

/- Yplanes -/
section
namespace Linnik2.Butternut.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I] {e f k : I → ℂ} {z w t : ℂ}

def head : Sheet := diff (join (fixed 1) Word.x)
  (fee 2 (join (sq Word.x) (sq Word.y)))
def wing (p q : Sheet) : Sheet :=
  diff (join (fixed 2) p) (join (sq p) (sq q))
def west : Sheet := wing (diff Word.u Word.x) (diff Word.v Word.y)
def east : Sheet := wing (diff (fee (-1) Word.u) Word.x) (diff (fee (-1) Word.v) Word.y)

structure Legal (z : Place) : Prop where
  disk : 0 ≤ bill z rad
  first : 0 ≤ bill z head
  second : 0 ≤ bill z west
  third : 0 ≤ bill z east

lemma legal [Nonempty I] (h : Three e f k z w t) :
    Legal ⟨z.re,z.im,w.re-t.re,w.im-t.im⟩ := by
  have h₁ := congrArg Complex.re h.total
  have h₂ := congrArg Complex.im h.total
  simp only [Complex.add_re,Complex.add_im,Complex.zero_re,Complex.zero_im] at h₁ h₂
  have ha := h.left.region.ha
  have hb := h.mid.region.ha
  have hc := h.right.region.ha
  simp only [Linden.a,Linden.size_as] at ha hb hc
  constructor
  · rw [bill_rad]
    exact disk h.left h.mid h.right h.ef h.fk h.ke
  · norm_num [head,Word.x,Word.y,bill_diff,bill_join,bill_fee,bill_sq,bill_fixed,bill_digit,spin]
    linarith only [ha]
  · norm_num [west,wing,Word.x,Word.y,Word.u,Word.v,bill_diff,bill_join,bill_sq,bill_fixed,
      bill_digit,spin]
    rw [show w.re-t.re-z.re = 2*w.re by linarith only [h₁],
      show w.im-t.im-z.im = 2*w.im by linarith only [h₂] ]
    linarith only [hb]
  · norm_num [east,wing,Word.x,Word.y,Word.u,Word.v,bill_diff,bill_join,bill_fee,bill_sq,
      bill_fixed,bill_digit,spin]
    rw [show t.re-w.re-z.re = 2*t.re by linarith only [h₁],
      show t.im-w.im-z.im = 2*t.im by linarith only [h₂] ]
    linarith only [hc]

def weight (p q r : Duo α) := face p p p (apply 2 1) + apply 2 (face p q r (-1))
lemma weight_eq [Nonempty I] (he : Linden.Frame e z) (hf : Linden.Frame f w) (ef : angled e f)
    (h : (𝔼 i, e i*f i) = t) :
    weight (twice z) (twice w) (twice t) = 23040*(mix e e z z+2*mix e f z w) := by
  rw [weight,diagonal_amount he,face_amount he hf ef h,scaled]
  norm_num
  ring

def main (p q r : Duo α) := weight p q r + weight q r p + weight r p q
lemma main_eq [Nonempty I] (h : Three e f k z w t) :
    main (twice z) (twice w) (twice t) = 23040 * signed e f k z w t := by
  rw [main,weight_eq h.left h.mid h.ef h.ef',weight_eq h.mid h.right h.fk h.fk',
    weight_eq h.right h.left h.ke h.ke',signed]
  ring

lemma lift_main (z : Place) (p q r : Duo Word) :
    Word.val z (main p q r) = main (Word.vec z p) (Word.vec z q) (Word.vec z r) := by
  simp only [main,weight,face,Word.plus,Word.scale,Word.neg,Word.vpoly,Word.vcov,Word.unit]

end
end Linnik2.Butternut.Violet
end
