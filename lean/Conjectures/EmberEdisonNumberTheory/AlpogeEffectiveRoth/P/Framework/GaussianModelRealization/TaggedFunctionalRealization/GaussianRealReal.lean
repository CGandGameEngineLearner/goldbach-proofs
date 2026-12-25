module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ZMemRange
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.MeasureIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def expMax (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def gaussianRealReal_2 (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace TagMatrixIccData
variable {r : CardMonoCondition E E} (h : TagMatrixIccData r) (ρ : PreorderSubMonotoneTagData r)
include h

theorem relEqENNReal_18 (e : E) (b : ℝ) :
    ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (gaussianRealReal_2 ‖e‖ b) := by
  obtain ⟨W⟩ := IciInnerProductSpaceTheory.leSupRightInProof h ρ
  rw [← IciInnerProductSpaceTheory.eNNRealEqRel h, ← IciInnerProductSpaceTheory.realIdentity_3 h W, IciInnerProductSpaceTheory.gaussianRealIdentity_4,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem relEqENNReal_21 (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.zMemRange ξ a ⟨0, 0⟩ ⊓ ρ.zMemRange η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (bivariateGaussianTail p q s a b) := by
  obtain ⟨W⟩ := IciInnerProductSpaceTheory.leSupRightInProof h ρ
  have corner := L2Filtration.jointRankMeasure_Ici_prod_Ici (IciInnerProductSpaceTheory.existsLogCard h W ξ) (IciInnerProductSpaceTheory.existsLogCard h W η) a b
  rw [IciInnerProductSpaceTheory.measureIdentity_22 h W ξ η hp hq hs, IciInnerProductSpaceTheory.stepEqRead_2, IciInnerProductSpaceTheory.readEqRel W
      (le_inf (IciInnerProductSpaceTheory.leSupRightLe ρ _ _ _) (IciInnerProductSpaceTheory.leSupRightLe ρ _ _ _)) (inf_le_left.trans (IciInnerProductSpaceTheory.leRflLe ρ _ _ _)),
    measureInProof_5, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)] at corner
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (IciInnerProductSpaceTheory.relDistinct_5 h ρ ξ a 0)
    (ρ.M.relBound_3 inf_le_left _)), ← corner]
  rfl

theorem matrixEqMul_13 (ξ : E) (β β' : ℝ) :
    r.matrixInProof_112 (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = expMax ‖ξ‖ β β' := by
  obtain ⟨ρ⟩ := r.hcolsMatrix
  obtain ⟨W⟩ := IciInnerProductSpaceTheory.leSupRightInProof h ρ
  have len := ρ.relEqENNReal_7 (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) fun _ : Unit => ⟨0, 0⟩
  have high : ρ.high (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩ := by
    simp [PreorderSubMonotoneTagData.high]
  have low : ρ.low (fun _ : Unit => ⟨0, 0⟩) = ρ.K ⟨0, 0⟩ := by simp [PreorderSubMonotoneTagData.low]
  rw [high, low, IciInnerProductSpaceTheory.relEqENNReal_19 h W, IciInnerProductSpaceTheory.gaussianRealIdentity_4, lintegral_map (by fun_prop) (by fun_prop)] at len
  rw [expMax, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), len]
  exact (ENNReal.toReal_ofReal (NNReal.coe_nonneg _)).symm

theorem matrixEqMul_16 (ζ : E) (β β' : ℝ) :
    r.matrixInProof_112 (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) = expMax ‖ζ‖ β β' := by
  rw [← h.matrixGeneralLinearGroup.matrixEqMul_13]
  refine congrArg NNReal.toReal (Eq.trans ?_ (r.tagIdentity _ _ _).symm)
  congr 1
  · funext o
    cases o <;> rfl
  · funext _
    simp [Tag.existsCharZeroIsAlgClosed]

end TagMatrixIccData
end ArithmeticProofFramework.FlatRealization
