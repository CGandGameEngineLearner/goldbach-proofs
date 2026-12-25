module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TgtSrc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open PointHyperplaneModel PerfectRingInfiniteTheory

theorem matrixEqMatrixIdentityEq {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N} (d : ZModSubAppLeComapData a b) {x x' z : M.F}
    (h : L2Filtration.IsOpposite (d.linearMapIff x) (d.linearMapIff x')) (hz : L2Filtration.PairingsCancelOnSteps x x' z) (t : ℝ≥0) :
    d.linearMapIff (z ⊞₂ t • x) = d.linearMapIff z ⊞₂ t • d.linearMapIff x := by
  simp only [ZModSubAppLeComapData.linearMapIff]
  rw [antisymmMatrixBoundEq, matrixEq]
  rw [matrixEq, matrixIdentity_2, matrixIdentity_2, (matrixIdentity_36 d.toLaxHom h hz).2.1]

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure SrcSubMembershipConstSrcData (σ : SubringGenEvalCanData K p) (l : ℝ≥0) (Φ : ZModTailDistSigData (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  srcInProof_2 : LogbPrimePrimeCondition p σ.B.m l
  fromBlocksIdentity : σ.S.d.linearMapIff Φ.fromBlocksIdentity = σ.B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0
  mulSumProdUnivTwo : σ.S.d.linearMapIff u = σ.B.subMembership (BoundedWeight.const l).logbPrimeSmul (BoundedWeight.const l).smulLogbPrime 0
  fixed : ∀ g, σ.S.src.a.smul (valuationEqOne_7 p succSuccInjective g) u = u
  comapBoundZeroLeOneLe : σ.X.IsBalancedAt 0 u
def srcInProof {σ : SubringGenEvalCanData K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F := u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

set_option linter.unusedSectionVars false
namespace SrcSubMembershipConstSrcData
variable {σ : SubringGenEvalCanData K p} {l : ℝ≥0} {Φ : ZModTailDistSigData (l • σ.X) 0} {u : σ.S.src.M.F} (h : SrcSubMembershipConstSrcData σ l Φ u)
include h
theorem subMembershipSrc : L2Filtration.IsOpposite (σ.S.d.linearMapIff Φ.fromBlocksIdentity) (σ.S.d.linearMapIff u) := by
  rw [h.fromBlocksIdentity, h.mulSumProdUnivTwo]
  exact σ.B.subMembership_7 _ _ 0
theorem srcInProof_4 : (l • σ.X).IsBalancedAt 0 u := (eqOrNeElim σ.X 0).smulStepCondition h.comapBoundZeroLeOneLe l
omit h in
theorem srcFixed (Φ : ZModTailDistSigData (l • σ.X) 0) : (l • σ.X).IsBalancedAt 0 Φ.fromBlocksIdentity :=
  (eqOrNeElim _ 0).stepInProof (ZModTailDistSigData.AtTopCondition_3.zModEqMatrix Φ Φ.comapBoundZeroLeOneLe).1 ((eqOrNeElim _ 0).smulStep (eqOrNeElim _ 0).constSmulConst _)
theorem srcIdentity (g : eventuallyFixingGL p) : σ.S.src.a.smul (valuationEqOne_7 p succSuccInjective g) (srcInProof l u) = srcInProof l u := by
  rw [srcInProof, coneIdentityActIdentityEq, PerfectRingInfiniteTheory.actIdentity, h.fixed, zModEq_2]
theorem srcInProof_3 : L2Filtration.IsOpposite (σ.S.d.linearMapIff Φ.b) (σ.S.d.linearMapIff (srcInProof l u)) := by
  have o : L2Filtration.IsOpposite (σ.S.d.linearMapIff ((l • σ.X).f 0)) (σ.S.d.linearMapIff ((l • σ.X).h 0)) := (σ.constInProof_3 l).aevalIff_3.comapBound
  rw [← Φ.addIdentity_308, srcInProof, matrixEqMatrixIdentityEq _ o (srcFixed Φ), matrixEqMatrixIdentityEq _ o.symm h.srcInProof_4.symm]
  exact (o.smul _).box h.subMembershipSrc (o.smulStepCondition (matrixIdentity_36 _ o (srcFixed Φ)).1 _)
    (o.smulStepCondition (matrixIdentity_36 _ o h.srcInProof_4).1 _)
theorem srcInProof_6 : L2Filtration.IsOpposite Φ.b (srcInProof l u) := matrixIdentityMatrixBound σ.S.d.toLaxHom h.srcInProof_3
theorem srcInProof_7 (δ : BoundedWeight) : L2Filtration.PairingsCancelOnSteps (σ.S.d.linearMapIff Φ.b) (σ.S.d.linearMapIff (srcInProof l u)) ((σ.B.ofWeight δ).f 1) := by
  have o := eqOrNeElim (σ.B.ofWeight δ) 1
  have aevalIff_3 := (σ.constInProof_3 l).aevalIff_3
  have kf : ∀ γ, (σ.B.ofWeight δ).IsBalancedAt 1 ((σ.B.ofWeight γ).f 0) := fun γ =>
    (σ.B.topBoxCondition γ δ).impTopSmulEq (eventuallyGtAtTopMono 1) (by simp) (valueNeZero_3 0) (.inl (by simp))
  have hMap : ∀ γ, (σ.B.ofWeight δ).IsBalancedAt 1 ((σ.B.ofWeight γ).h 0) := fun γ => (σ.B.topBoxCondition γ δ).inlInProof_21 _ zero_ne_one
  refine (matrixNonposMatrixIdentity h.srcInProof_3 o ?_ ?_).1
  · rw [← Φ.addIdentity_308, matrixEqMatrixIdentityEq _ aevalIff_3.comapBound (srcFixed Φ), h.fromBlocksIdentity, ← aevalIff_3.1]
    exact o.stepInProof (o.stepInProof (kf _) (hMap _)) (o.smulStep (kf _) _)
  · rw [srcInProof, matrixEqMatrixIdentityEq _ aevalIff_3.comapBound.symm h.srcInProof_4.symm, h.mulSumProdUnivTwo, ← aevalIff_3.2]
    exact o.stepInProof (o.stepInProof (kf _) (hMap _)) (o.smulStep (hMap _) _)
theorem srcInProof_5 {G : PointHyperplaneModel σ.S.src.a} (hc : Compatible σ.X G) (hG : Φ.AtTopCondition_3 G 0) (hu : G.IsBalancedAt 1 u) :
    L2Filtration.PairingsCancelOnSteps Φ.b (srcInProof l u) (G.f 1) ∧ L2Filtration.PairingsCancelOnSteps Φ.b (srcInProof l u) (G.h 1) := by
  have hc' : Compatible (l • σ.X) G := by simpa only [PointHyperplaneModel.xIdentity_5] using hc.smul l 1
  have o := eqOrNeElim G 1
  exact matrixNonposMatrixIdentity h.srcInProof_6 o (Φ.stepSmulStep hc' (hG 2 le_rfl) 0).1
    (o.stepInProof hu (o.smulStep (hc'.inlInProof_21 G zero_ne_one) _))
theorem srcBound {z : σ.S.src.M.F} (hf : conePairing z ((l • σ.X).f 0) = 0) (hh : conePairing z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ conePairing z Φ.fromBlocksIdentity) (h₂ : 0 ≤ conePairing z u) : L2Filtration.PairingsCancelOnSteps Φ.b (srcInProof l u) z ∧ 0 ≤ conePairing z (srcInProof l u) := by
  have h₃ := matrixBound z Φ.fromBlocksIdentity ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have h₄ := matrixBound z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [Φ.addIdentity_308, matrixIdentity_2, hf, mul_zero, add_zero] at h₃
  rw [matrixIdentity_2, hh, mul_zero, add_zero] at h₄
  exact ⟨h.srcInProof_6.comapBoundHA (add_nonneg (h₁.trans h₃) (h₂.trans h₄)), h₂.trans h₄⟩

theorem srcEqConst {T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)} (E : Ext (σ.S.finrankBound (valuationEqOne_7 p succSuccInjective)) T)
    {c : ZModSubAppLeComapData (σ.S.src.a.comp (valuationEqOne_7 p succSuccInjective)) T.src.a} (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom Φ.b (E.i.linearMapIff (srcInProof l u)))
    (hd : ∀ x, conePairing (σ.S.d.linearMapIff x) (σ.S.d.linearMapIff Φ.b) ≤ conePairing x Φ.b →
      L2Filtration.PairingsCancelOnSteps (σ.S.d.linearMapIff Φ.b) (σ.S.d.linearMapIff (srcInProof l u)) (σ.S.d.linearMapIff x) → T.d.linearMapIff (c.linearMapIff x) = E.i'.linearMapIff (σ.S.d.linearMapIff x)) :
    T.d.linearMapIff (c.linearMapIff Φ.H₀ ⊞₂ E.i.linearMapIff (srcInProof l u)) = E.i'.linearMapIff ((σ.B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 1) := by
  obtain ⟨-, split, prod, -⟩ := σ.evalRingHomIdentity h.srcInProof_2 Φ
  have o := h.srcInProof_3
  have primeWittVector_2 := h.srcInProof_7 (BoundedWeight.const l).primeLogbPrime
  have traceEqMul : L2Filtration.PairingsCancelOnSteps (σ.S.d.linearMapIff Φ.b) (σ.S.d.linearMapIff (srcInProof l u)) (σ.S.d.linearMapIff Φ.H₀) :=
    split ▸ o.stepInProof o.constSmul primeWittVector_2
  have e₁ := hd _ prod.le traceEqMul
  have e₂ : T.d.linearMapIff (E.i.linearMapIff (srcInProof l u)) = E.i'.linearMapIff (σ.S.d.linearMapIff (srcInProof l u)) := E.comm _
  have zModIdentity : conePairing (T.d.linearMapIff (c.linearMapIff Φ.H₀)) (T.d.linearMapIff (E.i.linearMapIff (srcInProof l u))) = conePairing (c.linearMapIff Φ.H₀) (E.i.linearMapIff (srcInProof l u)) := by
    rw [e₁, e₂, SubAppZModLeComapData.linearMapIff, SubAppZModLeComapData.linearMapIff, matrixIdentity_20, o.matrixIdentity_61 traceEqMul, prod]
    exact ((hc.topInProof.matrixIdentity_61 (hc.comapBound _)).trans (congrArg _ (hc.lowIdentity _))).symm
  refine (antisymmMatrixBoundEq T.d.toLaxHom zModIdentity.le).trans ?_
  change T.d.linearMapIff _ ⊞₂ T.d.linearMapIff _ = _
  rw [e₁, e₂, SubAppZModLeComapData.linearMapIff, SubAppZModLeComapData.linearMapIff, ← coneIdentity, split, boxMidIdentityEq (σ.S.d.linearMapIff Φ.b), o.xIdentity_4 primeWittVector_2]
  rfl

theorem appBound : ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext (σ.S.finrankBound (valuationEqOne_7 p succSuccInjective)) T) (Q : SubDegLowFlagData T.src.a),
    (∀ v ≠ 0, T.d.linearMapIff (Q.F v) = E.i'.linearMapIff ((σ.B.ofWeight (BoundedWeight.const l).primeLogbPrime).F (zMod_14 succSuccInjective v))) ∧
    (p ^ 2 + 1) * radius (Q.F (e p 0)) ^ 2 ≤ matrixInProof_54 (fun s => Q.F (pointVector s)) ^ 2 ∧
    (∀ G, Compatible σ.X G → Φ.AtTopCondition_3 G 0 → G.IsBalancedAt 1 u → Q.AtTopCondition_3 ((G.finrankBound succSuccInjective).topNullCondition E.i)) ∧
    ∀ z, conePairing z ((l • σ.X).f 0) = 0 → conePairing z ((l • σ.X).h 0) = 0 → 0 ≤ conePairing z Φ.H₀ → 0 ≤ conePairing z Φ.fromBlocksIdentity → 0 ≤ conePairing z u →
      0 ≤ conePairing (E.i.linearMapIff z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, statement_eq_proof_type, hd⟩ :=
    existsExtSrc (σ.S.finrankBound (valuationEqOne_7 p succSuccInjective)) Φ.b (srcInProof l u) h.srcInProof_3 Φ.filterUpwardsIsAlgClosedEq h.srcIdentity
  obtain ⟨Q, hQ, -, star, -, hG⟩ := Φ.appBound σ.S.src.one (σ.evalRingHomIdentity h.srcInProof_2 Φ).1.le c hc fun g => by
    rw [← E.i.zModEq, Action.subAppEq, h.srcIdentity]
  refine ⟨T, E, Q, fun v hvImpl => ?_, star, fun G hc' hK hu => ?_, fun z hf hh h₀ h₁ h₂ => ?_⟩
  · obtain ⟨g, rfl⟩ := zModIdentity_3 hvImpl
    rw [← Q.subgroupZMod_4 g _ (valueNeZero_3 0), T.d.zModEq, hQ, h.srcEqConst E hc hd, ← E.i'.zModEq, Action.subAppEq, addEqZMod_2 _ g 0]
  · obtain ⟨G', aevalIff_3, comapBoundZeroLeOneLe⟩ := hG G hK
    obtain ⟨kf, hMap⟩ := h.srcInProof_5 hc' hK hu
    have efImpl : c.linearMapIff ((G.finrankBound succSuccInjective).f 0) = E.i.linearMapIff ((G.finrankBound succSuccInjective).f 0) := statement_eq_proof_type _ (by rwa [coeffIdentity_10])
    have submoduleGt_4 : c.linearMapIff ((G.finrankBound succSuccInjective).h 0) = E.i.linearMapIff ((G.finrankBound succSuccInjective).h 0) := statement_eq_proof_type _ (by rwa [finrankBoundIdentity_2])
    rwa [SubDegLowFlagData.AtTopCondition_3, IsBalancedAt, IsBalancedAt, aevalIff_3.1, aevalIff_3.2, efImpl, submoduleGt_4] at comapBoundZeroLeOneLe
  · obtain ⟨mulLeCast, h₃⟩ := h.srcBound hf hh h₁ h₂
    rw [hQ]
    refine le_trans (add_nonneg ?_ ?_) (matrixBound _ _ _)
    · rw [← statement_eq_proof_type z mulLeCast]
      exact h₀.trans (matrixBound_10 c.toLaxHom _ _)
    · rwa [SubAppZModLeComapData.linearMapIff, SubAppZModLeComapData.linearMapIff, matrixIdentity_20]
end SrcSubMembershipConstSrcData

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
