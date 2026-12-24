import Conjectures.Bsd.ClosureDotPort03.DOT3_R501_PicNoI

/-! Private actual different-color Pic exchange on KB Tower. Source Width/Scalar
9bdc1cefc9311a1ccf8cc84797a28fba3eb5d990, Width/Pic 1fd77466dff6a138637361bc3609a119ed28d77e.
Actual accepted LevelsFromSeeds bb9a7278e1b6a8a3dbb7a60def54710dec955baf colorI additive.
No RootI adjoint; NEED-PC1. -/
namespace Dot3Private
open CategoryTheory Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG Conjectures.Bsd.SeedEcTower.AG.Space
open scoped Quaternion
theorem kb_colorI_additive_R503 (T : Tower) (a : Color) :
    (T.E.colorI kbI a).Additive := by
  classical
  cases a with
  | E => exact Hom.Additive.zero
  | M =>
    change Hom.Additive (@dite (Curve.aux.X KB ⟶ Curve.aux.X KB) kbI.isSome
      (Classical.propDecidable _) (fun h => (kbI.get h).hom) (fun _ => 0))
    rw [dite_eq_left (show kbI.isSome from True.intro)]
    intro R x y
    exact (kbRootI.map (algebraMap KB R)).proj_add x y

theorem scalar_zero_of_ne_R503 (T : Tower) (a b : Color) (h : a ≠ b)
    (q : Quaternion ℝ) : T.E.scalar kbI a b q = 0 := by
  have hc : T.E.colorId KB a b = 0 := by
    unfold Curve.colorId
    rw [dif_neg h.symm]
  have hz : (0 : (b.curve T.E).X KB ⟶ (a.curve T.E).X KB) ≫ T.E.colorI kbI a = 0 := by
    apply Hom.ext
    intro R z
    exact (kb_colorI_additive_R503 T a).map_zero
  apply Hom.ext
  intro R z
  rw [Curve.scalar,hc,hz]
  let F := evalAddHom ((a.curve T.E).X KB) z
  change F (gaussRe q • (0 : (b.curve T.E).X KB ⟶ (a.curve T.E).X KB) + gaussIm q • 0) = 0
  rw [map_add,map_zsmul,map_zsmul]
  change gaussRe q • (0 : (a.curve T.E).X KB R) + gaussIm q • 0 = 0
  calc
    _ = (0 : (a.curve T.E).X KB R) + 0 :=
      congrArg₂ (fun (u v : (a.curve T.E).X KB R) => u + v)
        (smul_zero (gaussRe q)) (smul_zero (gaussIm q))
    _ = 0 := add_zero 0

theorem pic_cross_comm_ne_R503 (T : Tower) (a b : Color) (h : a ≠ b)
    {Y : Space KB} (x : Y ⟶ (a.curve T.E).X KB) (y : Y ⟶ (b.curve T.E).X KB)
    (q : Quaternion ℝ) :
    (T.E.cross kbI a b x y q).pic = (T.E.cross kbI b a y x (star q)).pic := by
  rw [pic_cross_R500, pic_cross_R500,
    scalar_zero_of_ne_R503 T a b h q,
    scalar_zero_of_ne_R503 T b a h.symm (star q),
    Hom.comp_zero, Hom.comp_zero,
    pic_poincare_zero_R501, pic_poincare_zero_R501]
end Dot3Private
