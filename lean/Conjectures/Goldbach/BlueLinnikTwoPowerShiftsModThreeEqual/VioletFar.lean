import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletFarExpansion
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletMoment0
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletMoment1
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletMoment2
-- SPDX-License-Identifier: Apache-2.0

namespace Linnik2.Butternut.Violet.Far
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)

def total := join (join
  (join (join form0 form1) (join form2 form3))
  (prod rad (join (join form4 form5) (join form6 form7))))
  (join (prod head (join (join form8 form9) (join form10 form11)))
   (join (prod west (join form12 form13)) (prod east (join form14 form15))))

lemma total_nn (z : Place) (h : Legal z) : 0 ≤ bill z total := by
  simp only [total,bill_join,bill_prod]
  exact add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (good0 z) (good1 z)) (add_nonneg (good2 z) (good3 z)))
    (mul_nonneg h.disk (add_nonneg (add_nonneg (good4 z) (good5 z)) (add_nonneg (good6 z) (good7 z)))))
    (add_nonneg
      (mul_nonneg h.first (add_nonneg (add_nonneg (good8 z) (good9 z)) (add_nonneg (good10 z) (good11 z))))
      (add_nonneg (mul_nonneg h.second (add_nonneg (good12 z) (good13 z)))
        (mul_nonneg h.third (add_nonneg (good14 z) (good15 z)))))

variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]

def taxOne (p : Duo α) :=
  let d := pair p p
  apply 1001682 d + apply 148050 (d*d) + apply 708750 (d*(d*d))
def budget (p q r : Duo α) :=
  apply 4 (taxOne p) + taxOne q + taxOne r - main p q r

def cost (x y u v : α) := budget (apply 2 x,apply 2 y) (u-x,v-y) (-x-u,-y-v)
def goal : Word := cost Word.x Word.y Word.u Word.v

def compact := join (join block0 (prod rad block1))
  (join (prod head block2) (join (prod west block3) (prod east block4)))

lemma compact_val (z : Place) : bill z total = bill z compact := by
  unfold total compact
  rw [bill_join, bill_join z (join (join form0 form1) (join form2 form3)),
    bill_prod, bill_join z (prod head _), bill_prod, bill_join z (prod west _),
    bill_prod, bill_prod, confirm z _ _ checkBlock0, confirm z _ _ checkBlock1,
    confirm z _ _ checkBlock2, confirm z _ _ checkBlock3, confirm z _ _ checkBlock4]
  simp only [bill_join,bill_prod]

def reduced : Word :=
  apply 4 (taxOne (apply 2 Word.x,apply 2 Word.y)) + taxOne (Word.u-Word.x,Word.v-Word.y) + taxOne (-Word.x-Word.u,-Word.y-Word.v) -
    (expansion0 + expansion1 + expansion2)

lemma reduction (z : Place) : Word.val z goal = Word.val z reduced := by
  change Word.val z (apply 4 (taxOne (apply 2 Word.x,apply 2 Word.y)) + taxOne (Word.u-Word.x,Word.v-Word.y) + taxOne (-Word.x-Word.u,-Word.y-Word.v) -
    (orientation0 + orientation1 + orientation2)) = _
  unfold reduced
  simp only [Word.minus,Word.plus,expand0,expand1,expand2]

lemma checked : ok (diff compact reduced) = true := by decide +kernel

open Linnik2.Butternut.Word
lemma lift_one (v : Place) (p : Duo Word) : val v (taxOne p) = taxOne (vec v p) := by
  simp only [taxOne,Word.plus,Word.mul,Word.scale,vpair]

lemma lift_cost (z : Place) (a b c d : Word) :
    val z (cost a b c d) = cost (val z a) (val z b) (val z c) (val z d) := by
  simp only [cost,budget,Word.plus,Word.minus,Word.scale,lift_one,lift_main]
  simp only [vec,Word.scale,Word.minus,Word.neg]
lemma goal_val (z : Place) : val z goal = cost z.x z.y z.u z.v := by
  rw [goal,lift_cost,Word.xx,Word.yy,Word.uu,Word.vv]

lemma paid (z : Place) (h : Legal z) : 0 ≤ cost z.x z.y z.u z.v := by
  rw [←goal_val,reduction,Word.val,←confirm z _ _ checked,←compact_val]
  exact total_nn z h

variable {I : Type} [Fintype I] {e f k : I → ℂ} {z w t : ℂ}

lemma due [Nonempty I] (h : Three e f k z w t) :
    0 ≤ budget (twice z) (twice w) (twice t) := by
  have h₁ := congrArg Complex.re h.total
  have h₂ := congrArg Complex.im h.total
  simp only [Complex.add_re,Complex.add_im,Complex.zero_re,Complex.zero_im] at h₁ h₂
  have hp := paid _ (legal h)
  have q : ((w.re-t.re)-z.re,(w.im-t.im)-z.im) = twice w :=
    Prod.ext (by simp only [twice]; linarith only [h₁]) (by simp only [twice]; linarith only [h₂])
  have r : (-z.re-(w.re-t.re),-z.im-(w.im-t.im)) = twice t :=
    Prod.ext (by simp only [twice]; linarith only [h₁]) (by simp only [twice]; linarith only [h₂])
  change 0 ≤ cost z.re z.im (w.re-t.re) (w.im-t.im) at hp
  rw [cost,q,r] at hp
  norm_num [scaled] at hp
  exact hp

open Linden (size)
def dueOne (z : ℂ) :=
  695*size z + 1750*(0.00035*size z + 0.235*size z^2 + 4.5*size z^3)
lemma real_one (z : ℂ) : taxOne (twice z) = 5760 * dueOne z := by
  norm_num [taxOne,dueOne,twice_size,scaled]
  ring

lemma bound [Nonempty I] (h : Three e f k z w t) :
    flow e f k z w t ≤ dueOne z + (dueOne w + dueOne t)/4 := by
  have hp := due h
  rw [budget,main_eq h,real_one,real_one,real_one] at hp
  norm_num only [scaled,Nat.cast_ofNat] at hp
  rw [←signed_eq]
  linarith only [hp]

end
end Linnik2.Butternut.Violet.Far
