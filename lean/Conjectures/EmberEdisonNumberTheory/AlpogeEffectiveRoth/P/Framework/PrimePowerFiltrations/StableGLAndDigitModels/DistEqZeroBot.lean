module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ExistsSubfieldOnePoint
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {p : ℕ} [Fact p.Prime]

theorem cardInProof_25 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Ξ hyInProof_2 : M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2) (C : Finset (OnePoint (ZMod p)))
    {x y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ C, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (y v)) (h : ∀ v ∈ C, IsAsymptotic Ξ (x v) (y v)) (s) :
    radius (fibZMod p C x s) ≤ radius (fibZMod p C y s) ∧
      (radius (fibZMod p C y s) ≤ radius (fibZMod p C x s) → 3 ≤ C.card → s ∉ C → IsAsymptotic Ξ (fibZMod p C x s) (fibZMod p C y s)) := by
  obtain ⟨N, d, V', grImpl, bot⟩ := existsSubfieldOnePoint Ξ
  have statement_eq_proof_type : fibZMod p C (fun v => d.mapFiltration (x v)) s = d.mapFiltration (fibZMod p C y s) := by
    rw [bot C y s (matrixIdentity_174 powerSeriesCoeff_13 hy s).le]
    exact memMapInvFunEq (fun v hvImpl => dist_eq_zero.1 ((distIdentity_28 grImpl _ _).symm.trans (h v hvImpl))) s
  have matrixIdentityEq_2 : radius (fibZMod p C (fun v => d.mapFiltration (x v)) s) = radius (fibZMod p C y s) := by
    rw [statement_eq_proof_type]
    exact (L2Filtration.matrixIdentity_18 (d.app Unit) (d.rank_app Unit) (d.app_top Unit) (fibZMod p C y s) 0).2
  let x' : OnePoint (PrimeFieldClosure p) → M.F := fun v => x (Function.invFun (onePointEmbedding p) v)
  refine ⟨(smulContLe p (C.map (onePointEmbedding p)) x' (onePointEmbedding p s) d (onePointEmbedding p s)).trans matrixIdentityEq_2.le, fun le h3 hs => ?_⟩
  rw [IsAsymptotic, distIdentity_28 grImpl, ← statement_eq_proof_type, dist_eq_zero]
  exact distCardLeAntisymmGt p (C.map (onePointEmbedding p)) x' d (s := onePointEmbedding p s) (by simpa using h3) (by simpa using hs) (matrixIdentityEq_2.trans_le le)

end ArithmeticProofFramework.ResidueGeometry
