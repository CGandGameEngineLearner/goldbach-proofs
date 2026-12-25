module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SigTail
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.Approx
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.ValuationSubring
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.OutPrimeEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {a₂ : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInfiniteTheory
namespace ZModTailDistSigData
variable {X G : PointHyperplaneModel a} (Φ : ZModTailDistSigData X 0)
theorem powEqAevalIdentity : radius Φ.H₀ ^ 2 = X.aevalIdentity_4 := by
  rw [aevalIdentity_4, sub_eq_zero.1 (abs_nonpos_iff.1 Φ.norm)]
private theorem AtTopCondition_3.genInProof_6 (h : Φ.AtTopCondition_3 G 0) {i : ℕ} (hi : i ≤ 2) : G.IsBalancedAt i Φ.H₀ :=
  negNonposMatrix (h i hi)
private theorem genInProof_6 {i : ℕ} (hi : i ≤ 2) : X.IsBalancedAt i Φ.H₀ := negNonposMatrix (Φ.comapBoundZeroLeOneLe i hi)
theorem AtTopCondition_3.zModEqMatrix (h : Φ.AtTopCondition_3 G 0) :
    G.IsBalancedAt 0 Φ.b ∧ ∀ v ψ, IsNonzeroFinitelySupported p ψ → ψ v ≠ 0 → L2Filtration.PairingsCancelOnSteps (G.F (zMod_14 succSuccInjective v)) (G.H (finsuppLcomapDomain succSuccInjective ψ)) Φ.b ∧
      conePairing Φ.b (G.F (zMod_14 succSuccInjective v)) = 0 ∧ conePairing Φ.b (G.H (finsuppLcomapDomain succSuccInjective ψ)) = 0 :=
  ⟨eventuallyOfForall Φ (h.genInProof_6 Φ (by norm_num)), fun _ _ hψ hvImpl =>
    ⟨zMod_99 Φ (h.genInProof_6 Φ le_rfl) hψ hvImpl, matrixIdentity_302 Φ (h.genInProof_6 Φ le_rfl) hψ hvImpl⟩⟩
theorem zModEqZero_7 (h : polynomialMvPolynomial_2 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : IsNonzeroFinitelySupported p ψ) (h0 : ψ (e p 0) = 0)
    (hvImpl : ψ v ≠ 0) : L2Filtration.PairingsCancelOnSteps (G.F (zMod_14 succSuccInjective v)) (G.H (finsuppLcomapDomain succSuccInjective ψ)) Φ.H₀ ∧ conePairing Φ.H₀ (G.H (finsuppLcomapDomain succSuccInjective ψ)) = 0 :=
  zModEqZero_5 Φ (negNonposMatrix h) (valueNeZero_3 0) hψ h0 hvImpl
theorem stepSmulStep {ε : ℝ} (Φ : ZModTailDistSigData X ε) (hc : Compatible X G) (h : polynomialMvPolynomial_2 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) (i : ℕ) :
    G.IsBalancedAt (i + 1) Φ.b ∧ G.IsBalancedAt (i + 1) Φ.fromBlocksIdentity := by
  have hb := zModMatrix_5 Φ (negNonposMatrix h) i
  have ho := eqOrNeElim G (i + 1)
  exact ⟨hb, ho.stepInProof hb (ho.smulStep (hc.inlInProof_21 G (Nat.succ_ne_zero i).symm) _)⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem sumMatrixStep {z : M.F} (h₀ : X.IsBalancedAt 0 z) (h₁ : X.IsBalancedAt 1 z) :
    L2Filtration.PairingsCancelOnSteps X.V X.V' z ∧ conePairing z X.V = conePairing z (X.f 0) + conePairing z (X.f 1) := by
  have hf := inlRoot X (i := 1) (j := 0) one_ne_zero
  have hh := X.topConstSmul.inlInProof_21 X (i := 1) (j := 0) zero_ne_one
  exact ⟨(eqOrNeElim X 1).boxHz (eqOrNeElim X 0) hf hh h₁ h₀, (eqOrNeElim X 1).matrixBound hf h₁⟩
private theorem matrixEqPow_22 : conePairing Φ.H₀ (X.f 0) + conePairing Φ.H₀ (X.f 1) = (p + 1) * radius (X.f 0) ^ 2 :=
  sub_eq_zero.1 (abs_nonpos_iff.1 Φ.hMatrixBound_5)
theorem atTopTop : L2Filtration.PairingsCancelOnSteps X.V X.V' Φ.H₀ ∧ conePairing Φ.H₀ X.V = (p + 1) * radius (X.f 0) ^ 2 :=
  (sumMatrixStep (Φ.genInProof_6 zero_le_two) (Φ.genInProof_6 one_le_two)).imp_right fun h => h.trans Φ.matrixEqPow_22
theorem matrixIdentity_201 : conePairing Φ.H₀ (X.f 1) = (p + 1) * radius (X.f 0) ^ 2 / 2 - Φ.g := by
  rw [g]
  linarith [Φ.matrixEqPow_22]
theorem matrixEqPow_15 : conePairing Φ.b (X.f 0) = (p + 1) * radius (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [matrixIdentity_197 Φ (Φ.genInProof_6 zero_le_two), g]
  ring
private theorem genZeroLeTwo : X.IsBalancedAt 0 Φ.b := eventuallyOfForall Φ (Φ.genInProof_6 zero_le_two)
private theorem matrixEqPow_16 : conePairing Φ.b (X.h 0) = -((p + 1) * radius (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(eqOrNeElim X 0).matrixIdentity_61 Φ.genZeroLeTwo, matrixEqPow_15]
theorem addIdentity_308 : Φ.fromBlocksIdentity ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((eqOrNeElim X 0).symm.smul _).xIdentity_4 ((eqOrNeElim X 0).symm.smulStepCondition Φ.genZeroLeTwo.symm _)
theorem powIdentity_130 : radius Φ.b ^ 2 = (p + 1) ^ 2 * radius (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + radius Φ.fromBlocksIdentity ^ 2 := by
  rw [fromBlocksIdentity, powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixEqPow_16, (eqOrNeElim X 0).addMonoidAlgebraEqSupport]
  push_cast
  ring
theorem matrixEqPow_9 : conePairing Φ.sig Φ.fromBlocksIdentity = radius Φ.fromBlocksIdentity ^ 2 := by
  have l := eqOrNeElim X 0
  have V := X.zeroNeOneSub
  have hh := X.topConstSmul.inlInProof_21 X (i := 1) (j := 0) zero_ne_one
  obtain ⟨subInProof_64, hGenLeRfl⟩ := sumMatrixStep Φ.genZeroLeTwo (zModMatrix_5 Φ (Φ.genInProof_6 le_rfl) 0)
  obtain ⟨subringInProof_34, hSubring_18⟩ := sumMatrixStep l.constSmulConst hh
  have locFinrankCondition : X.IsBalancedAt 0 X.V' := l.stepInProof l.constSmulConst (X.topConstSmul.inlInProof_21 X one_ne_zero)
  have hSigEqStep : X.IsBalancedAt 0 Φ.sig := l.stepInProof (Φ.genInProof_6 zero_le_two) (l.smulStep locFinrankCondition _)
  have h₁ : conePairing (X.h 0) (X.f 1) = 0 := by
    rw [matrixIdentity, X.topConstSmul.matrixEqIntegral_2 (eventuallyGtAtTopMono 0) (valueNeZero_3 1)]
    simp
  have h₂ : conePairing (X.h 0) (X.f 0) = -radius (X.f 0) ^ 2 := (matrixIdentity _ _).trans (matrixIdentity_21 l).2.1
  have h₃ : conePairing (X.h 0) Φ.H₀ = conePairing Φ.b (X.h 0) := by
    rw [matrixIdentity, l.matrixIdentity_61 (Φ.genInProof_6 zero_le_two), l.matrixIdentity_61 Φ.genZeroLeTwo, matrixIdentity_197 Φ (Φ.genInProof_6 zero_le_two)]
  have hMatrixIdentity_131 : conePairing Φ.b Φ.sig = radius Φ.b ^ 2 + ((p : ℝ) + 1) / 2 * conePairing Φ.b (X.h 0) := by
    rw [sig, V.symm.matrixIdentity_151 Φ.atTopTop.1.symm subInProof_64.symm, V.matrixIdentity_61 subInProof_64, hGenLeRfl, (matrixIdentity_355 Φ (Φ.genInProof_6 le_rfl) 0).1,
      matrixIdentity, matrixEqPow_2 Φ (valueNeZero_3 0), l.matrixIdentity_61 Φ.genZeroLeTwo]
    push_cast
    ring
  have hMatrixIdentity_209 : conePairing (X.h 0) Φ.sig = conePairing Φ.b (X.h 0) + ((p : ℝ) + 1) / 2 * radius (X.f 0) ^ 2 := by
    rw [sig, V.symm.matrixIdentity_151 Φ.atTopTop.1.symm subringInProof_34.symm, V.matrixIdentity_61 subringInProof_34, hSubring_18, h₁, h₂, h₃]
    push_cast
    ring
  have hPowIdentityIdentity_7 := Φ.powIdentity_130
  rw [fromBlocksIdentity, l.symm.matrixIdentity_151 Φ.genZeroLeTwo.symm hSigEqStep.symm, matrixIdentity, hMatrixIdentity_131, matrixIdentity Φ.sig, hMatrixIdentity_209, matrixEqPow_16, ← fromBlocksIdentity]
  push_cast
  linarith
variable [IsAlgClosed K] (hM : M.mass = 1)
include hM
theorem sigEqPow : radius Φ.sig ^ 2 = X.S ^ 2 := by
  have hV : radius X.V' ^ 2 = 2 * radius (X.f 0) ^ 2 := by
    rw [X.zeroNeOneSub.addMonoidAlgebraEqSupport, PointHyperplaneModel.V, powEqMatrix, X.conePairing_F_F_eq_zero, X.powIdentity_12 (valueNeZero_3 1)]
    ring
  rw [sig, powEqMatrix, powEqAevalIdentity, redIdentity_5 hM, valuationIdentity_3, mul_pow, hV, matrixIdentity_2, X.zeroNeOneSub.matrixIdentity_61 Φ.atTopTop.1,
    Φ.atTopTop.2]
  push_cast
  ring
section submoduleCompletion
variable {a' : Action (eventuallyFixingGL p) N} {c : ZModSubAppLeComapData (a.comp (valuationEqOne_7 p succSuccInjective)) a'} {b' : N.F}
  (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom Φ.b b')
include hc
private theorem valuationSubringLeMatrix : (p ^ 2 + 1) * radius (valuationSubringInProof Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * radius Φ.fromBlocksIdentity ^ 2) ≤
    matrixInProof_54 (fun s => valuationSubringInProof Φ c b' (pointVector s)) ^ 2 := by
  have h₁ := Φ.finsuppEqAdd.trans_eq (add_zero _)
  have h₂ := matrixBound_34 Φ hc hM (Φ.genInProof_6 zero_le_two) ((p : ℝ≥0) / (p + 1))
  have hk : (p : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : ((p : ℝ) + 1) ^ 2 * (radius Φ.b ^ 2 + (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) ^ 2 * radius (X.f 0) ^ 2 -
      2 * (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * conePairing Φ.b (X.f 0)) =
      (p + 1) ^ 2 * radius Φ.b ^ 2 + p ^ 2 * radius (X.f 0) ^ 2 - 2 * p * (p + 1) * conePairing Φ.b (X.f 0) := by
    push_cast
    field_simp
  rw [h₃, matrixEqPow_15, powIdentity_130] at h₂
  rw [redIdentity_5 hM] at h₁
  rw [valuationSubringEqPow_2 Φ hc (valueNeZero_3 0), powEqAevalIdentity, redIdentity_5 hM, powIdentity_130]
  linarith
private theorem powLeMatrix_25 (hb' : ∀ g, a'.smul g b' = b') :
    X.S ^ 2 / 2 ≤ radius Φ.fromBlocksIdentity ^ 2 + conePairing (valuationSubringInProof Φ c b' (e p 0)) (valuationSubringInProof Φ c b' (e p 1)) := by
  have h₁ := Φ.valuationSubringLeMatrix hM hc
  have h₂ := matrixLePow_8 ((subAppEq_2 c.toLaxHom).trans hM) (fun s => valuationSubringInProof Φ c b' (pointVector s))
    (fun s => valuationSubringEqPow_2 Φ hc (valueNeZero_5 s)) fun _ _ h => matrixIdentity_274 Φ hb' h
  rw [valuationSubringEqPow_2 Φ hc (valueNeZero_3 0)] at h₁
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine le_of_mul_le_mul_left ?_ hp
  linarith
end submoduleCompletion
theorem powBoundInProof_176 : X.S ^ 2 / 2 ≤ radius Φ.fromBlocksIdentity ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ := existsZModFix ⟨M, a.comp (valuationEqOne_7 p succSuccInjective), hM⟩ Φ.b Φ.filterUpwardsIsAlgClosedEq
  linarith [Φ.powLeMatrix_25 hM hc hb', matrixNonpos_4 Φ hc hb']
theorem appBound (hb : radius Φ.fromBlocksIdentity ^ 2 ≤ X.S ^ 2 / 2) {a' : Action (eventuallyFixingGL p) N} (c : ZModSubAppLeComapData (a.comp (valuationEqOne_7 p succSuccInjective)) a')
    {b' : N.F} (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom Φ.b b') (hb' : ∀ g, a'.smul g b' = b') :
    ∃ Q : SubDegLowFlagData a', (∀ v, Q.F v = c.linearMapIff (Φ.H v) ⊞₂ b') ∧ Q.AtTopHQCondition ∧
      (p ^ 2 + 1) * radius (Q.F (e p 0)) ^ 2 ≤ matrixInProof_54 (fun s => Q.F (pointVector s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.linearMapIff (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : PointHyperplaneModel a, Φ.AtTopCondition_3 G 0 → ∃ G' : PointHyperplaneModel a', c.NullCondition (G.finrankBound succSuccInjective) G' ∧ Q.AtTopCondition_3 G' := by
  have hbl : radius Φ.fromBlocksIdentity ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (Φ.powBoundInProof_176 hM)
  have supportIdentity : conePairing (valuationSubringInProof Φ c b' (e p 0)) (valuationSubringInProof Φ c b' (e p 1)) = 0 :=
    le_antisymm (matrixNonpos_4 Φ hc hb') (by linarith [Φ.powLeMatrix_25 hM hc hb'])
  have star : (p ^ 2 + 1) * radius (valuationSubringInProof Φ c b' (e p 0)) ^ 2 ≤ matrixInProof_54 (fun s => valuationSubringInProof Φ c b' (pointVector s)) ^ 2 := by
    have := Φ.valuationSubringLeMatrix hM hc
    rw [hbl] at this
    linarith
  have flat : valuationSubringInProof Φ c b' (e p 0 + e p 1) ⊞₂ valuationSubringInProof Φ c b' (e p 1) = valuationSubringInProof Φ c b' (e p 0) ⊞₂ valuationSubringInProof Φ c b' (e p 1) := by
    have := outPrimeEq_2 (fun s => valuationSubringInProof Φ c b' (pointVector s))
      (fun s => (valuationSubringEqPow_2 Φ hc (valueNeZero_5 s)).trans (valuationSubringEqPow_2 Φ hc (valueNeZero_3 0)).symm)
      (fun _ _ h => (matrixIdentity_274 Φ hb' h).trans supportIdentity) star (a := OnePoint.infty) (b := (1 : ZMod p))
      (s := (0 : ZMod p)) (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
    simp only [pointVector, _root_.one_smul, _root_.zero_smul, add_zero] at this
    rw [boxMidIdentityEq, this, boxMidIdentityEq]
  refine ⟨⟨valuationSubringInProof Φ c b', fun g _ => valuationSubringIdentity_12 Φ hb' g, fun r v hr => by rw [valuationSubringInProof, Φ.smulTopEq r v hr, valuationSubringInProof], valuationSubringEqZero_3 Φ hc, supportIdentity,
    flat⟩, fun _ => rfl, fun _ => matrixNonpos_3 Φ hc hb', star, ?_, fun G hG => ?_⟩
  ·
    have signIdentity : X.IsBalancedAt 2 Φ.H₀ := Φ.genInProof_6 le_rfl
    have h₁ := (valuationSubringEqMatrix Φ hc (eqOrNeElim X 1) (zModMatrix_5 Φ signIdentity 0) (Φ.genInProof_6 one_le_two)).2
    rw [(matrixIdentity_355 Φ signIdentity 0).1, matrixIdentity_201] at h₁
    change dist (valuationSubringInProof Φ c b' (e p 0)) _ ^ 2 = _
    rw [ZModSubAppLeComapData.linearMapIff, integrableOnEqIoi, valuationIdentity_3, matrixIdentity_2, h₁, valuationSubringEqPow_2 Φ hc (valueNeZero_3 0), powEqAevalIdentity, redIdentity_5 hM,
      powIdentity_130, hbl, matrixIdentityLipschitzWithEq, X.powIdentity_12 (valueNeZero_3 1)]
    push_cast
    ring
  ·
    have signIdentity : G.IsBalancedAt 2 Φ.H₀ := hG.genInProof_6 Φ le_rfl
    have cardFactorial := zModMatrix_5 Φ signIdentity 0
    have traceEqMul : G.IsBalancedAt 1 (Φ.H (e p 1)) := by
      simpa using (zModEqZero_5 Φ signIdentity (v := e p 0) (valueNeZero_3 1) (eventuallyGtAtTopMono 0) (by simp) (by simp)).1
    have hk : c.DifferentiableOnIccCondition (G.finrankBound succSuccInjective) := by
      rw [ZModSubAppLeComapData.DifferentiableOnIccCondition, coeffIdentity_10, finrankBoundIdentity_2]
      exact (topDistIdentity hc (eqOrNeElim G 1) cardFactorial).1
    have aevalIff_3 := nullCondition_6 c hk
    refine ⟨_, aevalIff_3, ?_⟩
    rw [SubDegLowFlagData.AtTopCondition_3, IsBalancedAt, IsBalancedAt, aevalIff_3.1, aevalIff_3.2, coeffIdentity_10, finrankBoundIdentity_2]
    exact ⟨(valuationSubringEqMatrix Φ hc (eqOrNeElim G 1) cardFactorial (hG.genInProof_6 Φ one_le_two)).1, (valuationSubringEqMatrix Φ hc (eqOrNeElim G 1) cardFactorial traceEqMul).1⟩
end ZModTailDistSigData
theorem leAntisymmSqLeSq [IsAlgClosed K] (hM : M.mass = 1) {X P : PointHyperplaneModel a} (hc : Compatible X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * radius (P.f 0) ^ 2 ≤ P.aevalIdentity_4)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : ExpSymCondition X P := by
  have hu := redIdentityNullCondition hM hs
  refine ⟨hc, hu, le_antisymm (completionIdentityBound hM X hu) ((sq_le_sq₀ dist_nonneg (valueNonneg _)).1 ?_)⟩
  rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_2, matrixIdentity] at hd
  push_cast at hd
  change completionIdentity X P ^ 2 ≤ X.S ^ 2
  rw [completionIdentityEqPow hc]
  linarith

end ArithmeticProofFramework.ResidueGeometry
