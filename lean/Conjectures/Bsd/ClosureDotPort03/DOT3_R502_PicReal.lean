import Conjectures.Bsd.ClosureDotPort03.DOT3_R501_PicNoI

/-! Private pure-real Pic exchange subcase independent of RootI adjoint.
Original Width/Scalar 9bdc1cefc9311a1ccf8cc84797a28fba3eb5d990; actual GeoB cross/gauss coefficients and Poincare commutation.
NEED-PC1. -/
namespace Dot3Private
open CategoryTheory Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG Conjectures.Bsd.SeedEcTower.AG.Space
open scoped Quaternion
theorem pic_cross_comm_real_R502 (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
    (I : OptI A) (a : Color) {Y : Space A} (x y : Y ⟶ (a.curve E).X A)
    (q : Quaternion ℝ) (hq : q.imI = 0) :
    (E.cross I a a x y q).pic = (E.cross I a a y x (star q)).pic := by
  classical
  letI : CubeLaw := Conjectures.Bsd.ClosureRadcomCubeLaw
  have h₀ : gaussIm q = 0 := by simp [gaussIm,hq]
  have h₁ : gaussIm (star q) = 0 := by simp [gaussIm,hq]
  have hid : E.colorId A a a = 𝟙 ((a.curve E).X A) := by
    unfold Curve.colorId
    simp
  have hs (r : Quaternion ℝ) (hz : gaussIm r = 0) : E.scalar I a a r = gaussRe r • 𝟙 ((a.curve E).X A) := by
    rw [Curve.scalar,hid,hz,zero_smul,add_zero]
  have hcross (u v : Y ⟶ (a.curve E).X A) (r : Quaternion ℝ) (hz : gaussIm r = 0) :
      (E.cross I a a u v r).pic = gaussRe r • ((a.curve E).poincare u v).pic := by
    rw [pic_cross_R500, hs r hz]
    let F := precompAddHom ((a.curve E).X A) v
    have hv : v ≫ (gaussRe r • 𝟙 ((a.curve E).X A)) = gaussRe r • v := by
      calc
        _ = F (gaussRe r • 𝟙 ((a.curve E).X A)) := rfl
        _ = gaussRe r • F (𝟙 ((a.curve E).X A)) := map_zsmul F _ _
        _ = gaussRe r • v := by change gaussRe r • (v ≫ 𝟙 _) = _; rw [Category.comp_id]
    rw [hv]
    let D : (Y ⟶ (a.curve E).X A) →+ Y.Pic := .mk' (fun z => ((a.curve E).poincare u z).pic)
      (fun z w => (a.curve E).pic_poincare_add_right u z w)
    exact map_zsmul D (gaussRe r) v
  rw [hcross x y q h₀, hcross y x (star q) h₁]
  exact congrArg₂ (fun (n : ℤ) (p : Y.Pic) => n • p)
    (show gaussRe q = gaussRe (star q) by simp [gaussRe])
    (congrArg (fun L : Line Y => L.pic) ((a.curve E).poincare_comm x y))
end Dot3Private
