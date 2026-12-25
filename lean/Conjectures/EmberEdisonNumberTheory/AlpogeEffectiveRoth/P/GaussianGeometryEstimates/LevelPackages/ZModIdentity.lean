import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SubmoduleEqAevalDistinct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ExistsDepFinrankBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.IdealBoundLevel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.EvalGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.DistConditionInr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ForAllDataMemFlatMap

namespace ExplicitBounds.PrimeLevels

theorem zModIdentity_88 {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  push_cast at h₂ ⊢
  rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]

end ExplicitBounds.PrimeLevels
