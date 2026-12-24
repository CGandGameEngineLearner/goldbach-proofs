import Conjectures.Bsd.ClosureRadcomCubeLaw

/-! Private cross-line Picard identity from EC/Width/Pic.lean 1fd77466dff6a138637361bc3609a119ed28d77e.
Actual accepted GeoA ec5014bf9a9b9319fe436ce0960e1f94cf982d49 Line.pic, precompAddHom;
GeoB c8f2b007724bb708d770e39ca9befca7a845ead9 Poincare add and cross/scalar. No adjoint or full Pic claim. NEED-PC1. -/
namespace Dot3Private
open CategoryTheory Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG Conjectures.Bsd.SeedEcTower.AG.Space
open scoped Quaternion

theorem pic_cross_R500 (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
    (I : OptI A) (a b : Color) {Y : Space A}
    (x : Y ⟶ (a.curve E).X A) (y : Y ⟶ (b.curve E).X A) (q : Quaternion ℝ) :
    (E.cross I a b x y q).pic =
      ((a.curve E).poincare x (y ≫ E.scalar I a b q)).pic := by
  letI : CubeLaw := Conjectures.Bsd.ClosureRadcomCubeLaw
  let D : (Y ⟶ (a.curve E).X A) →+ Y.Pic :=
    .mk' (fun z => ((a.curve E).poincare x z).pic)
      (fun z w => (a.curve E).pic_poincare_add_right x z w)
  let H : ((b.curve E).X A ⟶ (a.curve E).X A) →+ Y.Pic :=
    D.comp (precompAddHom ((a.curve E).X A) y)
  rw [Curve.cross, map_add, map_zsmul, map_zsmul, Category.assoc, Curve.scalar]
  change gaussRe q • H (E.colorId A a b) +
    gaussIm q • H (E.colorId A a b ≫ E.colorI I a) =
    H (gaussRe q • E.colorId A a b + gaussIm q • (E.colorId A a b ≫ E.colorI I a))
  rw [map_add, map_zsmul, map_zsmul]
end Dot3Private
