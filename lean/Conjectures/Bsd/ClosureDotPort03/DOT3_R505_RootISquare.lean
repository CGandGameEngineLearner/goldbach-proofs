import Conjectures.Bsd.ClosureDotPort03.DOT3_R504_RotCompose
/-! Private actual RootI square cut. Original Rotation d101d96075c3e07ebc3c8353e56b0b500b4f3f4b & Gauss source.
Accepted GeoA Proj.toRaw negatives and GeoB RootI, Rot, projection. No Pic adjoint. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.Curve
open CategoryTheory AG AG.Space
theorem rot_neg_one_proj_R505 {E : Curve} {A : Type} [CommRing A] (P : E.Proj A) :
    (-1 : Rot E A).proj P = -P := by
  classical
  unfold Rot.proj
  split <;> apply Proj.toRaw_injective
  · next h =>
    rw [P.toRaw_neg_of_isUnit h]
    apply Raw.ext <;> simp [P.z_eq_one h]
  · next h =>
    rw [P.toRaw_neg_of_nonunit h]
    apply Raw.ext <;> simp [Rot.raw]

theorem rootI_proj_proj_R505 {A : Type} [CommRing A] (i : RootI A) (P : aux.Proj A) :
    i.proj (i.proj P) = -P := by
  unfold RootI.proj
  have e : Rot.gauss i * Rot.gauss i = -1 := Rot.ext i.mul_self
  rw [rot_proj_proj_R504, e, rot_neg_one_proj_R505]

theorem rootI_hom_hom_R505 {A : Type} [CommRing A] [aux.Smooth A] (i : RootI A) :
    i.hom ≫ i.hom = -(𝟙 (aux.X A)) := by
  apply Hom.ext
  intro R x
  exact rootI_proj_proj_R505 (i.map (algebraMap A R)) x
end Dot3Private
