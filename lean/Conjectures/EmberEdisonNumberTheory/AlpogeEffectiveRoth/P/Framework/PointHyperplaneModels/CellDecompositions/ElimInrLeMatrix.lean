module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.PderivEqAeval
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.IcoGe2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.SigEventuallyLeNhds
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.ComputableSizedCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInftyTheory PerfectRingInfiniteTheory PerfectRingPosTheory
variable [IsAlgClosed K]
theorem matrixBound_54 (hM : M.mass = 1) {ι : Type} [Fintype ι] (𝒢 : ι → PointHyperplaneModel a)
    (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ZModTailDistSigData (𝒢 i₀) ε) (Ψ : ZModTailDistSigData (𝒢 i₀).evalIdentity_3 ε), Φ.DerivationIntermediateFieldCondition ε ∧ (∀ i, Φ.AtTopCondition_3 (𝒢 i) ε) ∧
      conePairing Ψ.sig Ψ.fromBlocksIdentity - ε ≤ conePairing Φ.sig (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity) := by
  set X := 𝒢 i₀
  have hc : ∀ i, Compatible X (𝒢 i) := h i₀
  obtain ⟨η, hη, finrankBound_7⟩ := existsSubalgebraEndSubmoduleSystem hM hc h hε Finset.univ hε
  obtain ⟨j₁, hFibre, fibre⟩ := icoEqTop hM X hη
  obtain ⟨j₂, hSubringMembershipIdentity_4, hEvalIdentity_82⟩ := icoEqTop hM X.evalIdentity_3 hε
  set B := radius X.evalIdentity_3.onePointInfty_3 + ε + (p + 1) / 2 * radius (X.evalIdentity_3.f 0)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (valueNonneg _) hε)
    (mul_nonneg (by positivity) (valueNonneg _))
  obtain ⟨ϱ, hLamBound_3, j, hj, j', hj', θ', hIcoMembership, isOpenMemTarget⟩ := icoGe_2 (p := p) hM (onePoint_7 p K) (onePoint_6 p X.pointFiltration) (topEqOrNe X)
    (eqOrNeElim X 1).symm (memMapZModMem fun s => by rw [leftInverseInvFunInjective]; exact (X.topConstSmul.setoidInProof_5 s).1)
    (div_pos hε hB) (max j₁ j₂) (max hFibre hSubringMembershipIdentity_4)
  obtain ⟨Φ₀, H₀, pos, -, intermediateFieldAlgebraicNumbers⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left hLamBound_3) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hPosLeOfMaxLeRight, pos', -, -⟩ := hEvalIdentity_82 j (le_of_max_le_right hj) ϱ (le_of_max_le_right hLamBound_3) θ' hIcoMembership
  rw [← onePointMatrixEq, ← topEqSetoid hM, ← subgroupZModEqSetoid hM, ← H₀, ← hPosLeOfMaxLeRight, ← ZModTailDistSigData.sig, ← ZModTailDistSigData.sig] at isOpenMemTarget
  obtain ⟨Φ, D, cut, small⟩ := finrankBound_7 Φ₀
  refine ⟨Φ, Ψ, subLeSubLeftMulLeMulOfNonnegRight_2 (cut.intermediateFieldAlgebraicNumbers 0 intermediateFieldAlgebraicNumbers) hε.le, fun i n hn => ?_, ?_⟩
  · have V := (cut.distLeMul_8 fun k => topStep (h i k)).trans (valueNonpos_12 pos (hc i))
    have two := (cut.distLeMul_8 fun k => eqOrNeInl (h i k) 2).trans (valueNonpos_4 pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [addBound_209 (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity
    have comapBoundZeroLeOneLe : ∀ i, (𝒢 i).IsBalancedAt 0 u := fun i => subgroupZMod_45 pos' (hc i)
    have subCard := hxTopLe _ (supportMonomial_5 (p := p) X.antipodal j' 0 ϱ (comapBoundZeroLeOneLe i₀)) (a.smul (subgroupZMod_5 p 0 1) Ψ.sig)
    have evalBoundInProof := matrixLeDist u ((supportMonomial_3 p X.antipodal j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration (a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) Φ₀.sig
    have err : radius u * dist ((supportMonomial_3 p X.antipodal j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration (a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, coneIdentityActIdentityEq_2]
      exact (mul_le_mul (addBound_205 Ψ) isOpenMemTarget dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [matrixIdentity u, matrixIdentity u] at evalBoundInProof
    rw [cut.sig hc (valueNonpos_12 pos X.topConstSmul), ← matrixIdentity_104 a (subgroupZMod_5 p 0 1)]
    linarith [cut.matrixNonpos comapBoundZeroLeOneLe Φ₀.sig]
theorem elimInrLeMatrix (hM : M.mass = 1) (d : ZModSubAppLeComapData a b) {X : PointHyperplaneModel a} {X' : PointHyperplaneModel b} (hX : d.NullCondition X X')
    (z : N.F) (hz : L2Filtration.PairingsCancelOnSteps X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ZModTailDistSigData X ε) (Ψ : ZModTailDistSigData X.evalIdentity_3 ε), (∀ Z, Φ.ElimInrCondition_2 ε Z) ∧ (∀ Y, Φ.elimInr ε Y) ∧ (∀ Z, Ψ.ElimInrCondition_2 ε Z) ∧
      (∀ Y, Ψ.elimInr ε Y) ∧ conePairing (d.linearMapIff (a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) z - ε ≤ conePairing (d.linearMapIff Φ.sig) z := by
  obtain ⟨hV, hV'⟩ := posEq hX
  obtain ⟨realInProof_75, equivFinInProof_7⟩ := icoGe hM (topEqOrNe X) (eqOrNeElim X 1).symm (univInvFun_2 X.pointFiltration) (setoidInProof_12 X) (0 : K)
    d.toLaxHom (hV ▸ hV' ▸ X'.zeroNeOneSub :) z (hV ▸ hV' ▸ hz :) hε
  obtain ⟨j₁, hFibre, fibre⟩ := icoEqTop hM X hε
  obtain ⟨j₂, hSubringMembershipIdentity_4, hEvalIdentity_82⟩ := icoEqTop hM X.evalIdentity_3 hε
  obtain ⟨θ, hθ, θ', hIcoMembership, le⟩ := equivFinInProof_7 (max realInProof_75 (max hFibre hSubringMembershipIdentity_4)) (le_max_left _ _) (max j₁ j₂)
  obtain ⟨Φ, hPosVar, pos, var, -⟩ := fibre _ (le_max_left j₁ j₂) _ (le_max_of_le_right (le_max_left hFibre hSubringMembershipIdentity_4)) θ hθ
  obtain ⟨Ψ, hPosLeOfMaxLeRight, pos', var', -⟩ := hEvalIdentity_82 _ (le_max_right j₁ j₂) _ (le_max_of_le_right (le_max_right hFibre hSubringMembershipIdentity_4)) θ' hIcoMembership
  rw [← topEqSetoid hM, ← subgroupZModEqSetoid hM, ← hPosVar, ← hPosLeOfMaxLeRight] at le
  exact ⟨Φ, Ψ, fun Z => subLeSubLeftMulLeMulOfNonnegRight (pos Z) hε.le, var, fun Z => subLeSubLeftMulLeMulOfNonnegRight (pos' Z) hε.le, var', le⟩

end ArithmeticProofFramework.ResidueGeometry
