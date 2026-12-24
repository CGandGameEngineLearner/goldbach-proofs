import Conjectures.Bsd.ClosureDotPort03.DOT3_R505_RootISquare
import Conjectures.Bsd.ClosureDotPort03.DOT3_R506_RotRigid
import Conjectures.Bsd.ClosureDotPort03.DOT3_R501_PicNoI
/-! Actual original EC/Width/Poincare 0d1ffef9a3cc67d3dca3cbb4ab6480ff7595e5e5 negative theta and self pairing, via CubeLaw. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.Curve
open CategoryTheory AG AG.Space

theorem pic_theta_zero_R514 (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
    {Y : Space A} : ((E.theta A).pull (0 : Y ⟶ E.X A)).pic = 0 := by
  let a := ((E.theta A).pull (0 : Y ⟶ E.X A)).pic
  have h : a - (a+a) = 0 := by
    have hz := pic_poincare_zero_R501 E (0 : Y ⟶ E.X A)
    change ((E.theta A).pull ((0 : Y ⟶ E.X A)+0) - ((E.theta A).pull 0 + (E.theta A).pull 0)).pic = 0 at hz
    rw [add_zero,map_sub,map_add] at hz
    exact hz
  change a = 0
  calc
    a = -(a-(a+a)) := by abel
    _ = 0 := by rw [h,neg_zero]

theorem pic_theta_neg_R514 (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
    {Y : Space A} (x : Y ⟶ E.X A) :
    ((E.theta A).pull (-x)).pic = ((E.theta A).pull x).pic := by
  have hn : -x = x ≫ (-1 : Rot E A).hom := by
    apply Hom.ext
    intro R z
    change -(x z) = (((-1 : Rot E A).overR R).proj (x z))
    have hm : (-1 : Rot E A).overR R = (-1 : Rot E R) := by
      apply Rot.ext
      simp [Rot.overR]
    rw [hm, rot_neg_one_proj_R505]
  rw [hn]
  simp only [Line.pull_comp, Line.pic_pull, rot_pic_theta_R506]

theorem pic_poincare_self_R514 (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
    {Y : Space A} (x : Y ⟶ E.X A) :
    (E.poincare x x).pic = 2 • ((E.theta A).pull x).pic := by
  letI : CubeLaw := Conjectures.Bsd.ClosureRadcomCubeLaw
  let D : (Y ⟶ E.X A) →+ Y.Pic := .mk' (fun z => (E.poincare x z).pic)
    (fun z w => E.pic_poincare_add_right x z w)
  have h : (E.poincare x (-x)).pic = -(E.poincare x x).pic := map_neg D x
  change ((E.theta A).pull (x + -x) - ((E.theta A).pull x + (E.theta A).pull (-x))).pic = -(E.poincare x x).pic at h
  rw [add_neg_cancel, map_sub, map_add, pic_theta_zero_R514 E,
    pic_theta_neg_R514 E x, zero_sub] at h
  rw [two_smul]
  exact (neg_injective h).symm
end Dot3Private
