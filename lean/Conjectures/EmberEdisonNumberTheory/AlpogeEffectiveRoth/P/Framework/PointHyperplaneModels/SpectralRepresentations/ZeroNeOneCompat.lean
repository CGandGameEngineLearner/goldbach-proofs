module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.HdSurjectiveOfNeZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.MatrixLeSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 ZeroNeOneOnePointTheory

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
namespace PointHyperplaneModel
def submonoidInProof_7 (A B Y : PointHyperplaneModel a) : ℝ :=
  -conePairing (Y.pointFiltration (1 : ZMod p)) (A.pointFiltration (0 : ZMod p) ⊞₂ B.pointFiltration OnePoint.infty)
variable {X Y Z L A B : PointHyperplaneModel a}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem Compatible.valueNonneg_57 (h : Compatible X Y) : 0 ≤ pairing X Y := by
  have := (Y.setoidInProof_4 zModNeOnePoint).matrixNonpos (X.pointFiltration (1 : ZMod p))
  rw [matrixIdentity_161 h zero_ne_one'.symm, matrixIdentity_161 h onePointNeZMod.symm] at this
  linarith
theorem Le.leAddOfNonnegRightValueNonnegLe (h : Le X Y) (hX : Compatible X Z) (hY : Compatible Y Z) : pairing X Z ≤ pairing Y Z := by
  obtain ⟨W, hW⟩ := h
  have conjInProof_6 := hW.topBoxCondition_2 hX hY
  rw [hW.tendstoGtAtTop_4 hX conjInProof_6]
  exact le_add_of_nonneg_right conjInProof_6.valueNonneg_57
theorem submonoidEqMatrix (A B Y : PointHyperplaneModel a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    submonoidInProof_7 A B Y = -conePairing (Y.pointFiltration u) (A.pointFiltration s ⊞₂ B.pointFiltration t) := by
  obtain ⟨g, hg⟩ := setoidIdentity_10 (a := a) zModNeOnePoint zero_ne_one' onePointNeZMod h₁ h₂ h₃
  rw [submonoidInProof_7, ← matrixIdentity_145 (a := a) g, continuousContinuousEq, (hg A).1, (hg B).2.1, (hg Y).2.2]
theorem submonoidIdentity (A B Y : PointHyperplaneModel a) : submonoidInProof_7 A B Y = submonoidInProof_7 B A Y := by
  rw [submonoidEqMatrix B A Y zModNeOnePoint.symm onePointNeZMod zero_ne_one', boxMidIdentityEq, submonoidInProof_7]
theorem submonoidIdentity_3 {A' B' C : PointHyperplaneModel a} (hA : IsBoxSum A C A') (hB : IsBoxSum B C B') (hAB : Compatible A B) (Y) :
    submonoidInProof_7 A' B' Y = submonoidInProof_7 A B Y := by
  rw [submonoidInProof_7, hA.setoidInProof, hB.setoidInProof, IdealIndRenameBindData.hnEq (C.setoidInProof_4 zModNeOnePoint) (setoidInProof_6 hA.1 zModNeOnePoint)
    (setoidInProof_10 hB.1 zModNeOnePoint), submonoidInProof_7]
theorem submonoidIdentity_6 (s t : ℝ≥0) (A B Y : PointHyperplaneModel a) : submonoidInProof_7 (s • A) (s • B) (t • Y) = s * t * submonoidInProof_7 A B Y := by
  rw [submonoidInProof_7, submonoidInProof_7, smulEqSetoid, smulEqSetoid, smulEqSetoid, ← boxIdentity, matrixIdentity_9]
  ring
theorem submonoidIdentity_2 (h : IsBoxSum B Z A) (hZImpl : Compatible Z Y) : submonoidInProof_7 A B Y = pairing Z Y / 2 := by
  rw [submonoidInProof_7, h.symm.setoidInProof, IdealIndRenameBindData.equivEqZero (B.setoidInProof_4 zModNeOnePoint) (setoidInProof_6 h.1.symm zModNeOnePoint), matrixIdentity,
    matrixIdentity_161 hZImpl zero_ne_one']
  ring
theorem submonoidBound {A₁ A₂ B₁ B₂} (hA : IsBoxSum A₁ A₂ A) (hB : IsBoxSum B₁ B₂ B) (h₁₁ : Compatible A₁ B₁)
    (h₁₂ : Compatible A₁ B₂) (h₂₁ : Compatible A₂ B₁) (h₂₂ : Compatible A₂ B₂) (Y) :
    submonoidInProof_7 A B Y ≤ submonoidInProof_7 A₁ B₁ Y + submonoidInProof_7 A₂ B₂ Y := by
  have ne := zModNeOnePoint (p := p)
  rw [submonoidInProof_7, submonoidInProof_7, submonoidInProof_7, hA.setoidInProof, hB.setoidInProof, IdealIndRenameBindData.elimBoxEq_2 (A₂.setoidInProof_4 ne) (B₂.setoidInProof_4 ne.symm) (setoidInProof_6 hA.1 ne)
    (setoidInProof_10 h₂₁.symm ne) (setoidInProof_10 h₁₂ ne.symm) (setoidInProof_6 hB.1 ne.symm) (setoidInProof_10 h₂₂ ne.symm)]
  linarith [matrixBound (Y.pointFiltration (1 : ZMod p)) (A₁.pointFiltration (0 : ZMod p) ⊞₂ B₁.pointFiltration OnePoint.infty)
    (A₂.pointFiltration (0 : ZMod p) ⊞₂ B₂.pointFiltration OnePoint.infty)]
theorem submonoidBound_3 {Y₁ Y₂} (h : IsBoxSum Y₁ Y₂ Y) (A B) : submonoidInProof_7 A B Y ≤ submonoidInProof_7 A B Y₁ + submonoidInProof_7 A B Y₂ := by
  rw [submonoidInProof_7, submonoidInProof_7, submonoidInProof_7, h.setoidInProof, matrixIdentity, matrixIdentity (Y₁.pointFiltration _), matrixIdentity (Y₂.pointFiltration _)]
  linarith [matrixBound (A.pointFiltration (0 : ZMod p) ⊞₂ B.pointFiltration OnePoint.infty) (Y₁.pointFiltration (1 : ZMod p)) (Y₂.pointFiltration (1 : ZMod p))]
theorem setoidConditionEqOrNe (h : Compatible X Z) (hN : submonoidInProof_7 Z X X ≤ (pairing Z X - pairing X X) / 2) : Le X Z := by
  refine SetoidCondition_3.le (fun s t u hst hsuImpl => ?_) h.symm
  rcases eq_or_ne t u with rfl | htu
  · rfl
  · exact setoidIdentity_14 h.symm hst hsuImpl (submonoidEqMatrix Z X X hst hsuImpl htu ▸ hN)
variable [IsAlgClosed K] (hM : M.mass = 1)
include hM
theorem ExpSymCondition.le {P : PointHyperplaneModel a} (h : ExpSymCondition X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  refine ⟨setoidConditionEqOrNe h.compat (matrixLeSub_2 hM h zModNeOnePoint _), ?_⟩
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [PointHyperplaneModel.mulIdentity_29, mul_inv_cancel₀ hp, PointHyperplaneModel.xIdentity_5]
  have hc : Compatible ((p : ℝ≥0)⁻¹ • P) X := by simpa only [PointHyperplaneModel.xIdentity_5] using h.compat.symm.smul (p : ℝ≥0)⁻¹ 1
  simpa only [e] using (setoidConditionEqOrNe hc (matrixLeSub_4 hM (e.symm ▸ h) hc zModNeOnePoint _)).smul p
end PointHyperplaneModel

end ArithmeticProofFramework.ResidueGeometry
