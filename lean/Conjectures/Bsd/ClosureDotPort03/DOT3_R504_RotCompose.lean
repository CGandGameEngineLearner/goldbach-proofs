import Conjectures.Bsd.ClosureExportTowerBridge.BridgeDefs
/-! Private original EC/Width/Rotation.lean d101d96075c3e07ebc3c8353e56b0b500b4f3f4b
composition cut, actual accepted GeoB Rot/raw/spec/factor. No RootI adjoint or Pic identity. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.Curve
open CategoryTheory AG AG.Space
theorem rot_raw_raw_R504 {E : Curve} {A : Type} [CommRing A]
    (u v : Rot E A) (p : Raw A) : v.raw (u.raw p) = (u*v).raw p :=
  Raw.ext rfl rfl (mul_assoc ..)
theorem rot_proj_proj_R504 {E : Curve} {A : Type} [CommRing A]
    (u v : Rot E A) (P : E.Proj A) : v.proj (u.proj P) = (u*v).proj P := by
  refine (Proj.scale_unique ((v.factor_isUnit (u.proj P)).mul (u.factor_isUnit P))
    ((u*v).factor_isUnit P) ?_).1
  rw [← Raw.scale_scale, ← Rot.spec, ← Rot.raw_scale, ← Rot.spec,
    rot_raw_raw_R504, Rot.spec]
end Dot3Private
