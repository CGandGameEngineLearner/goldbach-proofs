module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TsubTsubEqMinTsubAddMin
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SuppBack
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.MatrixIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.Hat

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel PerfectRingInfiniteTheory

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N} {d : ZModSubAppLeComapData a b} {X Y : PointHyperplaneModel a}
  {X' : PointHyperplaneModel b} (Φ : ZModTailDistSigData Y 0) {B : SpectralRepresentation X'} {γ : BoundedWeight (p := p)}

theorem addIdentity_419 {Y' : PointHyperplaneModel b} (hY : d.NullCondition Y Y') :
    d.linearMapIff Φ.fromBlocksIdentity = d.linearMapIff Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  have h := matrixIdentity_36 d.toLaxHom hY.comapBound (ZModTailDistSigData.AtTopCondition_3.zModEqMatrix Φ Φ.comapBoundZeroLeOneLe).1
  rw [hY.2, ZModTailDistSigData.fromBlocksIdentity, ZModSubAppLeComapData.linearMapIff, ZModSubAppLeComapData.linearMapIff, ZModSubAppLeComapData.linearMapIff, antisymmMatrixBoundEq, matrixEq]
  rw [matrixEq, matrixIdentity_2, matrixIdentity_2, h.2.2]
theorem sigEqAdd {Y' : PointHyperplaneModel b} (hY : d.NullCondition Y Y') :
    d.linearMapIff Φ.sig = d.linearMapIff Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  obtain ⟨h₁, h₂⟩ := tsubTsubEqMinEq hY
  have topInProof : L2Filtration.IsOpposite (d.linearMapIff Y.V) (d.linearMapIff Y.V') := h₁.symm ▸ h₂.symm ▸ Y'.zeroNeOneSub
  have h := matrixIdentity_36 d.toLaxHom topInProof Φ.atTopTop.1
  rw [← h₂, ZModTailDistSigData.sig, ZModSubAppLeComapData.linearMapIff, ZModSubAppLeComapData.linearMapIff, ZModSubAppLeComapData.linearMapIff, antisymmMatrixBoundEq, matrixEq]
  rw [matrixEq, matrixIdentity_2, matrixIdentity_2, h.2.2]

variable [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1)
include hN in
theorem signIdentityFinrankBound (hX : d.NullCondition X X') (hK : Φ.AtTopCondition_3 X 0) (B : SpectralRepresentation X') (i : ℕ) :
    NegZeroBoxCondition B (i + 1) (d.linearMapIff Φ.b) := fun δ => by
  have signIdentity := fun t => (B.finrankBound hN succSuccInjective).comapBound hN ((d.linearMapIff Φ.b).step t) (fun v φ hφ hvImpl => by
    have topInProof := zMod_83 X' hφ hvImpl
    change L2Filtration.PairingsCancelAt (X'.F (zMod_14 succSuccInjective v)) (X'.H (finsuppLcomapDomain succSuccInjective φ)) _
    rw [hX.F (zModNeZero_5 succSuccInjective (vNeZero_2 hvImpl)), hX.H (hφ.finsuppLcomapDomain succSuccInjective)] at topInProof ⊢
    exact (matrixIdentity_36 d.toLaxHom topInProof ((hK.zModEqMatrix Φ).2 v φ hφ hvImpl).1).1 t) δ (e p i) (coordFunctional p i)
    (eventuallyGtAtTopMono i) (by simp)
  simp only [B.finrankBoundIdentity_3, coeffIdentity_10, finrankBoundIdentity_2, addIdentity_72] at signIdentity
  exact ⟨fun t => by rw [L2Filtration.PairingsCancelAt, (signIdentity t).1, (signIdentity t).2, add_zero],
    PerfectRingOnePointTheory.matrixEqZero_31 (fun t => (signIdentity t).1) (normIdentity _ (valueNeZero_3 _))⟩

include hM in
theorem powEqMatrix_10 {P : N.F} (h0 : conePairing (d.linearMapIff Φ.b) P = 0) (h₁ : radius P ^ 2 ≤ conePairing (d.linearMapIff Φ.H₀) P)
    (h₂ : radius P ^ 2 = (p + 1) ^ 2 * radius (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    radius Φ.fromBlocksIdentity ^ 2 = Y.S ^ 2 / 2 ∧ d.linearMapIff Φ.H₀ = d.linearMapIff Φ.b ⊞₂ P ∧ conePairing (d.linearMapIff Φ.H₀) (d.linearMapIff Φ.b) = conePairing Φ.H₀ Φ.b := by
  have hH : radius (d.linearMapIff Φ.H₀) ^ 2 = (p + 1) ^ 2 * radius (Y.f 0) ^ 2 / 2 + Y.S ^ 2 := by
    rw [ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq, Φ.powEqAevalIdentity, redIdentity_5 hM]
  have hw : radius (d.linearMapIff Φ.b ⊞₂ P) ^ 2 = radius Φ.b ^ 2 + radius P ^ 2 := by
    rw [powEqMatrix, h0, ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq, mul_zero, add_zero]
  have hb : conePairing Φ.H₀ Φ.b = radius Φ.b ^ 2 := matrixEqPow_2 Φ (valueNeZero_3 0)
  have h₃ : conePairing Φ.H₀ Φ.b ≤ conePairing (d.linearMapIff Φ.H₀) (d.linearMapIff Φ.b) := matrixBound_10 _ _ _
  have h₄ := matrixBound (d.linearMapIff Φ.H₀) (d.linearMapIff Φ.b) P
  have h₅ := Φ.powIdentity_130
  have h₆ := Φ.powBoundInProof_176 hM
  have eq : d.linearMapIff Φ.H₀ = d.linearMapIff Φ.b ⊞₂ P := xEqY (by linarith) (by linarith)
  rw [← eq] at hw
  rw [← eq, matrixEqPow] at h₄
  exact ⟨by linarith, eq, by linarith⟩

omit [IsAlgClosed K] in
theorem zMod_8 {u : N.F} (h₁ : NegZeroBoxCondition B 1 u) :
    u ⊞₂ (B.ofWeight γ.primeLogbPrime).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.ofWeight γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.ofWeight γ).h 0 ⊞₂ B.subMembership γ.logbPrimeSmul γ.smulLogbPrime 1 := by
  set t := ((p : ℝ≥0) + 1) / 2
  have hl := (subMembershipBox B γ zero_ne_one).smul t
  have o := (eqOrNeElim (B.ofWeight γ) 1).symm
  have hSubGt_3 := eqOrNeElim (B.ofWeight γ.primeLogbPrime) 1
  have primeWittVector_2 := o.smulStepCondition (eqOrNeExacts (B.topBoxCondition γ.primeLogbPrime γ) 1 1).symm t
  have comapBound : ∀ {v}, NegZeroBoxCondition B 1 v → _ := fun h => o.smulStepCondition (h γ).1.symm t
  rw [← icoSmul, V', boxIdentity, ← (o.smul t).elimShiftEq ((o.smul t).stepInProof (comapBound h₁) primeWittVector_2) (comapBound hl),
    ← (o.smul t).elimShiftEq (comapBound (h₁.box hl)) primeWittVector_2, boxMidIdentityEq _ (t • (B.ofWeight γ).h 0),
    ← hSubGt_3.elimShiftEq (hl _).1 (h₁ _).1, boxMidIdentityEq (t • (B.ofWeight γ).h 0)]

include hM hN in
theorem evalRingHomIdentity (hX : d.NullCondition X X') (hK : Φ.AtTopCondition_3 X 0) (hγ : d.NullCondition Y (B.ofWeight γ))
    (h₁ : radius ((B.ofWeight γ.primeLogbPrime).f 1) ^ 2 ≤ conePairing (d.linearMapIff Φ.H₀) ((B.ofWeight γ.primeLogbPrime).f 1))
    (h₂ : radius ((B.ofWeight γ.primeLogbPrime).f 1) ^ 2 = (p + 1) ^ 2 * radius (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    radius Φ.fromBlocksIdentity ^ 2 = Y.S ^ 2 / 2 ∧ d.linearMapIff Φ.H₀ = d.linearMapIff Φ.b ⊞₂ (B.ofWeight γ.primeLogbPrime).f 1 ∧
      conePairing (d.linearMapIff Φ.H₀) (d.linearMapIff Φ.b) = conePairing Φ.H₀ Φ.b ∧ d.linearMapIff Φ.sig = d.linearMapIff Φ.fromBlocksIdentity ⊞₂ B.subMembership γ.logbPrimeSmul γ.smulLogbPrime 1 ∧
      ∀ δ i, 1 ≤ i → (B.ofWeight δ).IsBalancedAt i (d.linearMapIff Φ.fromBlocksIdentity) ∧ conePairing (d.linearMapIff Φ.fromBlocksIdentity) ((B.ofWeight δ).f i) = 0 := by
  have hb := signIdentityFinrankBound Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := powEqMatrix_10 Φ hM (hb 0 γ.primeLogbPrime).2 h₁ h₂
  have e₄ := addIdentity_419 Φ hγ
  refine ⟨e₁, e₂, e₃, by rw [sigEqAdd Φ hγ, e₂, e₄, zMod_8 (hb 0)], fun δ i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact e₄ ▸ (hb i).box ((subMembershipBox B γ (Nat.succ_ne_zero i).symm).smul _) δ

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSigTheory
