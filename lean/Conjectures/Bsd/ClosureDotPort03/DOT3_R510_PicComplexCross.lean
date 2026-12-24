import Conjectures.Bsd.ClosureDotPort03.DOT3_R507_RootIPoincare
import Conjectures.Bsd.ClosureDotPort03.DOT3_R501_PicNoI
/-! Actual same-color complex Picard cross commutation from original Width/Scalar 9bdc1cef and Width/Pic 1fd774. Genuine Gaussian integer membership, RootI adjoint candidate. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.Curve
open CategoryTheory AG AG.Space
open scoped Quaternion

theorem gaussIm_star_R510 (q : Quaternion ℝ) (hq : q ∈ qIntI) :
    gaussIm (star q) = -gaussIm q := by
  obtain ⟨_,⟨b,hb⟩,_,_⟩ := mem_qIntI_iff.mp hq
  unfold gaussIm
  rw [Quaternion.imI_star, ← hb, ← Int.cast_neg,
    Int.floor_intCast, Int.floor_intCast]

theorem pic_cross_comm_M_R510 (T : Tower) {Y : Space KB}
    (x y : Y ⟶ aux.X KB) (q : Quaternion ℝ) (hq : q ∈ qIntI) :
    (T.E.cross kbI .M .M x y q).pic = (T.E.cross kbI .M .M y x (star q)).pic := by
  letI : CubeLaw := Conjectures.Bsd.ClosureRadcomCubeLaw
  have hI : T.E.colorI kbI .M = kbRootI.hom := by
    classical
    simp [Curve.colorI, kbI, OptI.some]
  have hadj : (aux.poincare x (y ≫ kbRootI.hom)).pic =
      - (aux.poincare y (x ≫ kbRootI.hom)).pic := by
    rw [aux.poincare_comm x (y ≫ kbRootI.hom),
      rootI_pic_poincare_adjoint_R507 kbRootI y x]
    let D : (Y ⟶ aux.X KB) →+ Y.Pic := .mk' (fun z => (aux.poincare y z).pic)
      (fun z w => aux.pic_poincare_add_right y z w)
    exact map_neg D (x ≫ kbRootI.hom)
  have hr : gaussRe (star q) = gaussRe q := by simp [gaussRe]
  have hi := gaussIm_star_R510 q hq
  have hid : T.E.colorId KB .M .M = 𝟙 (aux.X KB) := by
    unfold Curve.colorId
    simp
  have hs (r : Quaternion ℝ) : T.E.scalar kbI .M .M r =
      gaussRe r • 𝟙 (aux.X KB) + gaussIm r • kbRootI.hom := by
    rw [Curve.scalar,hid,hI] <;> rfl
  have hcross (u v : Y ⟶ aux.X KB) (r : Quaternion ℝ) :
      (T.E.cross kbI .M .M u v r).pic = gaussRe r • (aux.poincare u v).pic +
        gaussIm r • (aux.poincare u (v ≫ kbRootI.hom)).pic := by
    let D : (Y ⟶ aux.X KB) →+ Y.Pic := .mk' (fun z => (aux.poincare u z).pic)
      (fun z w => aux.pic_poincare_add_right u z w)
    let H := D.comp (precompAddHom (aux.X KB) v)
    calc
      _ = H (T.E.scalar kbI .M .M r) := pic_cross_R500 T.E kbI .M .M u v r
      _ = H (gaussRe r • 𝟙 (aux.X KB) + gaussIm r • kbRootI.hom) := congrArg (fun f : aux.X KB ⟶ aux.X KB => H f) (hs r)
      _ = H (gaussRe r • 𝟙 (aux.X KB)) + H (gaussIm r • kbRootI.hom) := map_add H _ _
      _ = gaussRe r • H (𝟙 (aux.X KB)) + gaussIm r • H kbRootI.hom :=
        congrArg₂ (fun (a b : Y.Pic) => a+b) (map_zsmul H _ _) (map_zsmul H _ _)
      _ = _ := rfl
  calc
    _ = gaussRe q • (aux.poincare x y).pic + gaussIm q • (aux.poincare x (y ≫ kbRootI.hom)).pic := hcross x y q
    _ = gaussRe (star q) • (aux.poincare y x).pic + gaussIm (star q) • (aux.poincare y (x ≫ kbRootI.hom)).pic := by
      apply congrArg₂ (fun (a b : Y.Pic) => a+b)
      · exact congrArg₂ (fun (n : ℤ) (p : Y.Pic) => n • p) hr.symm (congrArg (fun L : Line Y => L.pic) (aux.poincare_comm x y))
      · calc
          _ = gaussIm q • (-(aux.poincare y (x ≫ kbRootI.hom)).pic) := congrArg (fun p : Y.Pic => gaussIm q • p) hadj
          _ = (-gaussIm q) • (aux.poincare y (x ≫ kbRootI.hom)).pic := (smul_neg _ _).trans (neg_smul _ _).symm
          _ = _ := congrArg (fun (n : ℤ) => n • (aux.poincare y (x ≫ kbRootI.hom)).pic) hi.symm
    _ = _ := (hcross y x (star q)).symm
end Dot3Private
