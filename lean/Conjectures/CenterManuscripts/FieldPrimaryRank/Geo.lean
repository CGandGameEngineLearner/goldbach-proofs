import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Primary

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical

open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Geo

abbrev Vec (F : Type) := Fin 3 → F
abbrev Rows (F : Type) := Fin 3 → Vec F

variable {F : Type} [Field F] {W : Projective F}
def row (P : W.toAffine.Point) : Vec F :=
  match P with
  | .zero => ![0,1,0]
  | .some x y _ => ![x,y,1]

abbrev pt (W : Projective F) := Point.toAffine W

lemma ns (P : W.toAffine.Point) : W.Nonsingular (row P) := by
  cases P with
  | zero => exact nonsingular_zero
  | some x y e => exact (nonsingular_some ..).mpr e

lemma pnz {v : Vec F} (h : W.Nonsingular v) : v ≠ 0 := by
  intro e
  have hy := Y_ne_zero_of_Z_eq_zero h (show v 2 = 0 by rw [e];rfl)
  exact hy (show v 1 = 0 by rw [e]; rfl)

lemma rep (P : W.toAffine.Point) : pt W (row P) = P := by
  cases P with
  | zero => exact Point.toAffine_zero
  | some x y e => exact Point.toAffine_some ((nonsingular_some ..).mpr e)

lemma regular [W.IsElliptic] {v : Vec F} (hv : v ≠ 0) (h : W.Equation v) : W.Nonsingular v := by
  by_cases hz : v 2 = 0
  · have hx := X_eq_zero_of_Z_eq_zero h hz
    have hy : v 1 ≠ 0 := fun he => hv (by funext i;fin_cases i;exact hx;exact he;exact hz)
    rw [nonsingular_of_Z_eq_zero hz]
    exact ⟨h,Or.inr (by simp [hx,hy])⟩
  rw [nonsingular_of_Z_ne_zero hz,← Affine.equation_iff_nonsingular,← equation_of_Z_ne_zero hz]
  exact h

lemma repr_eq {v : Vec F} (h : W.Nonsingular v) : v ≈ row (pt W v) := by
  by_cases hz : v 2 = 0
  · rw [pt,Point.toAffine_of_Z_eq_zero hz]
    exact equiv_zero_of_Z_eq_zero h hz
  rw [pt,Point.toAffine_of_Z_ne_zero h hz]
  exact equiv_some_of_Z_ne_zero hz

def Cross (v w : Vec F) : Prop := ∀ i j, v i * w j = v j * w i

lemma cross_equiv {v w : Vec F} (h : v ≈ w) : Cross v w := by
  obtain ⟨u,rfl⟩ := h
  intro i j
  change (u.val * w i)*w j = (u.val * w j)*w i
  ring

lemma cross_eq {v w : Vec F} (hv : v ≠ 0) (hw : w ≠ 0) (h : Cross v w) : v ≈ w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  change w i ≠ 0 at hi
  have ha : v i ≠ 0 := by
    intro he
    apply hv
    funext j
    have hh := h j i
    rw [he,zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right hi
  refine ⟨Units.mk0 (v i / w i) (div_ne_zero ha hi),?_⟩
  funext j
  change v i / w i * w j = v j
  rw [div_mul_eq_mul_div,div_eq_iff hi,h i j]

lemma cross_sum [DecidableEq F] {v w z : Vec F} (hv : W.Nonsingular v) (hw : W.Nonsingular w)
    (hz : W.Nonsingular z) (h : Cross (W.addXYZ v w) z)
    (hn : pt W v ≠ pt W w) : pt W z = pt W v + pt W w := by
  have hd : ¬v ≈ w := fun he => hn (Point.toAffine_of_equiv he)
  rw [← add_of_not_equiv hd] at h
  unfold pt;rw [← Point.toAffine_add hv hw]
  exact (Point.toAffine_of_equiv (cross_eq (pnz (nonsingular_add hv hw)) (pnz hz) h)).symm

lemma cross_of_sum [DecidableEq F] {v w z : Vec F} (hv : W.Nonsingular v) (hw : W.Nonsingular w)
    (hz : W.Nonsingular z) (h : pt W z = pt W v + pt W w) : Cross (W.addXYZ v w) z := by
  by_cases hd : v ≈ w
  · obtain ⟨u,rfl⟩ := hd
    change Cross (W.addXYZ (u.val • w) w) z
    rw [show W.addXYZ (u.val • w) w = (u.val * 1)^2 • W.addXYZ w w from
      by simpa using W.addXYZ_smul w w u.val 1,addXYZ_self]
    intro i j
    rw [show (![0,0,0] : Vec F) = 0 by ext k;fin_cases k <;>rfl,smul_zero];simp
  rw [← add_of_not_equiv hd]
  have ht := repr_eq (nonsingular_add hv hw)
  rw [show pt W (W.add v w) = pt W z from (Point.toAffine_add hv hw).trans h.symm] at ht
  exact cross_equiv (Setoid.trans ht (Setoid.symm (repr_eq hz)))

end Geo

end
end PRank
