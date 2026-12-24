import Conjectures.Bsd.ClosureDotPort03.DOT3_R505_RootISquare
import Conjectures.Bsd.ClosureDotPort03.DOT3_R506_RotRigid
import Conjectures.Bsd.ClosureRadcomCubeLaw.Compat
/-! Actual RootI theta and Poincare adjoint. Original Rotation d101d96075c3e07ebc3c8353e56b0b500b4f3f4b and Poincare 0d1ffef9a3cc67d3dca3cbb4ab6480ff7595e5e5. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.Curve
open CategoryTheory AG AG.Space

theorem rootI_additive_R507 {A : Type} [CommRing A] [aux.Smooth A] (i : RootI A) : i.hom.Additive :=
  fun R P Q => (i.map (algebraMap A R)).proj_add P Q

theorem rootI_pic_theta_R507 {A : Type} [CommRing A] [aux.Smooth A] (i : RootI A) :
    i.hom.pic (aux.theta A).pic = (aux.theta A).pic :=
  rot_pic_theta_R506 (Rot.gauss i)

theorem rootI_pic_poincare_hom_hom_R507 {A : Type} [CommRing A] [aux.Smooth A]
    (i : RootI A) {Y : Space A} (x y : Y ⟶ aux.X A) :
    (aux.poincare (x ≫ i.hom) (y ≫ i.hom)).pic = (aux.poincare x y).pic := by
  have ha : (x ≫ i.hom)+(y ≫ i.hom) = (x+y) ≫ i.hom := by
    apply Hom.ext
    intro R z
    exact ((rootI_additive_R507 i).map_add (x z) (y z)).symm
  have ht (f : Y ⟶ aux.X A) : ((aux.theta A).pull (f ≫ i.hom)).pic = ((aux.theta A).pull f).pic := by
    simp only [Line.pull_comp, Line.pic_pull, rootI_pic_theta_R507]
  unfold Curve.poincare
  rw [ha]
  simp only [map_sub,map_add,ht]

theorem rootI_pic_poincare_adjoint_R507 {A : Type} [CommRing A] [aux.Smooth A]
    (i : RootI A) {Y : Space A} (x y : Y ⟶ aux.X A) :
    (aux.poincare (x ≫ i.hom) y).pic = (aux.poincare x (-(y ≫ i.hom))).pic := by
  have hsq : (y ≫ i.hom) ≫ i.hom = -y := by
    rw [Category.assoc, rootI_hom_hom_R505, Hom.comp_neg, Category.comp_id]
  have hn : (-(y ≫ i.hom)) ≫ i.hom = -((y ≫ i.hom) ≫ i.hom) := by
    apply Hom.ext
    intro R z
    exact (rootI_additive_R507 i).map_neg ((y ≫ i.hom) z)
  have h : (-(y ≫ i.hom)) ≫ i.hom = y := by rw [hn,hsq,neg_neg]
  simpa only [h] using rootI_pic_poincare_hom_hom_R507 i x (-(y ≫ i.hom))
end Dot3Private
