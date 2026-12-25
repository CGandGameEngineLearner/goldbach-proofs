module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.SubmoduleSpanCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.FramePre

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace GridTensorNetworks

def loadInProof_2 : Fin 4 → weierstrassCurveSubmodule := ![(0, false), (1, false), (0, true), (1, true)]

def loadInProof (i : Fin 4) (b : Bool) : weierstrassCurveSubmodule := loadInProof_2 (DyadicCycleBound.resultantIffRoots i b)

open AddSelfDivTwoLeEdivOfMulLeTheory in
private theorem finCasesInProof_6 {g : ℕ} (s : LamDenseIsDenseLamData g) (i : Fin 4) :
    MatrixTranslateIsSymmPhaseCases (toFunInvFun (succCastSucc s (loadInProof i false))) (toFunInvFun (succCastSucc s (loadInProof i true))) ∨
      MatrixTranslateIsSymmPhaseCases (toFunInvFun (succCastSucc s (loadInProof i true))) (toFunInvFun (succCastSucc s (loadInProof i false))) := by
  fin_cases i <;> simp [MatrixTranslateIsSymmPhaseCases, toFunInvFun, succCastSucc, loadInProof, loadInProof_2, DyadicCycleBound.resultantIffRoots] <;> omega

theorem loadBound (κ : ℕ) : ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane)
    (hm : mvPolynomialMatrix κ → Λ), Function.Injective pos ∧ (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : LamDenseIsDenseLamData (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : MeasureProdCondition (κ * h) → Λ,
      ∑ s, ∑ i, load s i * dist (pos (π (succCastSucc s (loadInProof i false)))) (pos (π (succCastSucc s (loadInProof i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (lastInProof e))) (pos (hm (existsTop e))) ≤ 3 := by
  refine ⟨AddSelfDivTwoLeEdivOfMulLeTheory.framePre κ, inferInstance, inferInstance, fun p => AddSelfDivTwoLeEdivOfMulLeTheory.surjectiveIffValuation p, fun e => ⟨_, AddSelfDivTwoLeEdivOfMulLeTheory.framePreMembership e⟩,
    AddSelfDivTwoLeEdivOfMulLeTheory.injectiveInProof_44.comp Subtype.val_injective, AddSelfDivTwoLeEdivOfMulLeTheory.distIdentity_46, fun p q => ?_, fun h hh load hl => ?_⟩
  · linarith [AddSelfDivTwoLeEdivOfMulLeTheory.distLeMul_40 p.2 q.2]
  · obtain ⟨t, ht, hbest⟩ := AddSelfDivTwoLeEdivOfMulLeTheory.logBound_8 hh
      (fun w : LamDenseIsDenseLamData (κ * h) × Fin 4 => AddSelfDivTwoLeEdivOfMulLeTheory.toFunInvFun (succCastSucc w.1 (loadInProof w.2 false)))
      (fun w => AddSelfDivTwoLeEdivOfMulLeTheory.toFunInvFun (succCastSucc w.1 (loadInProof w.2 true))) (fun w => finCasesInProof_6 w.1 w.2)
      (fun w => load w.1 w.2) fun w => hl w.1 w.2
    refine ⟨fun e => ⟨_, AddSelfDivTwoLeEdivOfMulLeTheory.boxMemFramePre ht e⟩, ?_, fun e => ?_⟩
    · simpa only [Fintype.sum_prod_type] using hbest
    · linarith [AddSelfDivTwoLeEdivOfMulLeTheory.distLeOne_2 ht e]

end GridTensorNetworks

end ArithmeticProofFramework
