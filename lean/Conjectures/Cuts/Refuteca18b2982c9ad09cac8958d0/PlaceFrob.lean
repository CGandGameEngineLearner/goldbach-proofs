import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.Countermodels
import Conjectures.GeneralizedRamanujan.GeometricFrobeniusLift

namespace TS

open LFInfra.LocalGlobalWild
open ResearchSupport.Defs.Ramanujan.C3.FrobWork
open IsLocalRing

theorem placeFrob :
    let F := RatFunc (ZMod 2)
    ∃ (v : ValuationSubring F) (V : ValuationSubring (AlgebraicClosure F))
      (g : V.decompositionSubgroup F),
      IsDiscreteValuationRing v ∧ Finite (ResidueField v) ∧
      V.comap (algebraMap F (AlgebraicClosure F)) = v ∧
      ∀ x : V, V.valuation ((g⁻¹).val x.val - x.val ^ Nat.card (ResidueField v)) < 1 := by
  classical
  intro F
  let w := ratFuncInftyPlace (ZMod 2)
  let v : {v : ValuationSubring F // IsDiscreteValuationRing v} :=
    ⟨w.valSubring, isDiscreteValuationRing w (ratFunc_isGlobalFunctionField _ inferInstance)⟩
  obtain ⟨l⟩ := construct_lift F (ZMod 2) v
  refine ⟨v.val,l.A,l.frob,v.property,residue_finite F (ZMod 2) v,l.above,?_⟩
  intro x
  let q := Nat.card (ResidueField v.val)
  apply (l.A.valuation_lt_one_iff ((l.frob⁻¹ • x) - x ^ q)).mp
  apply (residue_eq_zero_iff _).mp
  rw [map_sub,map_pow]
  exact sub_eq_zero.mpr (l.geometric (residue _ x))

end TS
