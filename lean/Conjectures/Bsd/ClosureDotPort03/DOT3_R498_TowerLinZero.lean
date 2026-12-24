import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs

/-! Private origin gate for actual Tower linear map. Accepted GeoA ec5014bf9a9b9319fe436ce0960e1f94cf982d49,
GeoB c8f2b007724bb708d770e39ca9befca7a845ead9, LevelsFromSeeds bb9a7278e1b6a8a3dbb7a60def54710dec955baf
supplies colorId/colorI proof pattern. No Pic equality assumed/proved. NEED-PC1. -/
namespace Dot3Private
open CategoryTheory Conjectures.Bsd.SeedEcTower AG AG.Space

theorem lin_additiveR498 (T : Tower) (B : QMat ℕ ℕ) :
    (T.E.lin kbI color color B).Additive := by
  classical
  have hid (a b : Color) : (T.E.colorId KB a b).Additive := by
    unfold Curve.colorId
    split
    · subst b; exact Hom.Additive.id
    · exact Hom.Additive.zero
  have hi (a : Color) : (T.E.colorI kbI a).Additive := by
    cases a with
    | E => exact Hom.Additive.zero
    | M =>
      change Hom.Additive (@dite (Curve.aux.X KB ⟶ Curve.aux.X KB) kbI.isSome
        (Classical.propDecidable _) (fun h => (kbI.get h).hom) (fun _ => 0))
      rw [dite_eq_left (show kbI.isSome from True.intro)]
      intro R x y
      exact (kbRootI.map (algebraMap KB R)).proj_add x y
  have hs (a b : Color) (q : Quaternion ℝ) : (T.E.scalar kbI a b q).Additive := by
    unfold Curve.scalar
    exact ((hid a b).zsmul _).add (((hid a b).comp (hi a)).zsmul _)
  unfold Curve.lin
  apply Hom.Additive.pi
  intro i
  change (∑ᶠ j, T.E.axis KB color j ≫ T.E.scalar kbI (color i) (color j) (B i j)) ∈ additives _ _
  rw [finsum_def]
  split
  · exact (additives _ _).sum_mem (fun j _ =>
      (show (T.E.axis KB color j).Additive from Hom.Additive.proj).comp (hs _ _ _))
  · exact (additives _ _).zero_mem

theorem lin_zeroR498 (T : Tower) (B : QMat ℕ ℕ) :
    (0 : pt KB ⟶ T.X) ≫ T.E.lin kbI color color B = 0 := by
  apply Hom.ext
  intro R z
  exact (lin_additiveR498 T B).map_zero

end Dot3Private
