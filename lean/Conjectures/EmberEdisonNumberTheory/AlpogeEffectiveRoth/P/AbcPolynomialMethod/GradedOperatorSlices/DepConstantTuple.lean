import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ConstantTuple2

namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (submoduleDep_5 submoduleDep_4 wittVector_2 valuationLtOne_2 submoduleDep_6)

theorem depConstantTuple : PrimeDepCondition_23 := by
  intro p _ ι V _ _ dep N e y y' K hy
  suffices h : ConstantTuple.submoduleSubmodule_3 p dep ((1 - e) * N) y K ≤
      (submoduleSubmodule_4 p dep N ((1 - e) * N)
        (((K.map (maxIdentitySubmodule e)).map (G.pointInProof y')).map (negLeNegTransLt e))).comap
        (submoduleDep_5 p dep (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ((1 - e) * N)).subtype from fun F hF => h hF
  induction K with
  | atom a =>
    cases a with
    | t z T θ =>
      intro F hF
      have h := ExplicitBounds.DepZMODTheory.depDepIdentity_3 p dep (y z) (y' z) T T (θ * ((1 - e) * N)) (fun l _ => hy z l)
        le_rfl hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) (y' z)) (valuationLtOne_2 T) (((1 - e) * θ - e + e) * N)
      rw [show ((1 - e) * θ - e + e) * N = θ * ((1 - e) * N) by ring]
      exact h
    | c ω γ =>
      intro F hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) (fun l => (ω l : ℝ)) (((1 - e) * γ + e - e) * N)
      rw [show ((1 - e) * γ + e - e) * N = γ * ((1 - e) * N) by ring]
      exact hF
  | sup x x' ih ih' =>
    intro F hF
    exact ⟨ih hF.1, ih' hF.2⟩
  | inf x x' ih ih' =>
    exact sup_le (ih.trans (Submodule.comap_mono le_sup_left))
      (ih'.trans (Submodule.comap_mono le_sup_right))

end Arithmetic.AbcPolynomialMethod
