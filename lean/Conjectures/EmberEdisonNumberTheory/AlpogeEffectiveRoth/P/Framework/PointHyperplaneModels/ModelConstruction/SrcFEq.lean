module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.FinSrc
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.DenseDenseBaseToNNRealCoeData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.MatrixNonneg
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SrcFixed
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SubgroupZModEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.Over

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PointHyperplaneModel
namespace SubringGenEvalCanData
variable (σ : SubringGenEvalCanData K p)
def ConstXIdentityCondition (G : PointHyperplaneModel σ.S.src.a) : Prop := ∃ (γ : BoundedWeight (p := p)) (C : ℝ≥0), σ.SrcCompatAevalIffTgtData G γ ∧ Le G (C • σ.X)
theorem constXIdentity : σ.ConstXIdentityCondition σ.X :=
  ⟨.const 1, 1, by simpa only [PointHyperplaneModel.xIdentity_5] using σ.constInProof_3 1, by rw [PointHyperplaneModel.xIdentity_5]; exact Le.reflImpl _⟩
theorem ConstXIdentityCondition.push {σ : SubringGenEvalCanData K p} {G} (h : σ.ConstXIdentityCondition G) {T} (E : Ext σ.S T) : (σ.push E).ConstXIdentityCondition (G.topNullCondition E.i) :=
  let ⟨γ, C, hasImpl, le⟩ := h
  ⟨γ, C, hasImpl.push E, evalIdentityFinrankBoundEq_2 E.i C σ.X ▸ le.topNullCondition E.i⟩
theorem ConstXIdentityCondition.evalIdentity_3 {σ : SubringGenEvalCanData K p} {G} (h : σ.ConstXIdentityCondition G) : σ.evalIdentity_3.ConstXIdentityCondition G.evalIdentity_3 :=
  let ⟨γ, C, hasImpl, le⟩ := h
  ⟨γ, C, hasImpl.evalIdentity_3, evalIdentityIdentity_6 C σ.X ▸ le.evalIdentity_3⟩
omit [IsAlgClosed K] in
private theorem ConstXIdentityCondition.topBoxCondition {σ : SubringGenEvalCanData K p} {G} (h : σ.ConstXIdentityCondition G) : Compatible σ.X G :=
  let ⟨_, _, hasImpl, _⟩ := h
  hasImpl.compat
private theorem existsSubgroupZModExt_3 {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T) (Φ : ZModTailDistSigData (l • σ.X.topNullCondition E.i) 0), Φ.ValuationCondition E.i ∧
      T.d.linearMapIff Φ.fromBlocksIdentity = (σ.push E).B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0 ∧
      ∀ G, σ.ConstXIdentityCondition G → Φ.AtTopCondition_3 (G.topNullCondition E.i) 0 := by
  obtain ⟨T, E, Φ, good, subMembership⟩ := σ.valuationConditionEqPush hl
  refine ⟨T, E, ?_⟩
  rw [← evalIdentityFinrankBoundEq_2]
  exact ⟨Φ, good, subMembership, fun G ⟨_, _, hasImpl, le⟩ => σ.finSrc hl hasImpl le E.i Φ good⟩
theorem matrixBound_221 {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.linearMapIff u = (σ.push E).B.subMembership (BoundedWeight.const l).logbPrimeSmul (BoundedWeight.const l).smulLogbPrime 0 ∧
      (∀ g, T.src.a.smul (valuationEqOne_7 p succSuccInjective g) u = u) ∧ (σ.X.topNullCondition E.i).IsBalancedAt 0 u ∧
      (∀ G, σ.ConstXIdentityCondition G → (G.topNullCondition E.i).IsBalancedAt 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordFunctional p 2 v = 0 → IsNonzeroFinitelySupported p ψ → ψ v ≠ 0 → L2Filtration.PairingsCancelAt (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ conePairing (L2Filtration.ofLatticeElement (E.i.hom.app Unit A)) u := by
  obtain ⟨T, E, Φ, good, subMembership, comapBoundZeroLeOneLe⟩ := σ.evalIdentity_3.existsSubgroupZModExt_3 (l := l) (by rwa [SpectralRepresentation.evalIdentityIdentity_19])
  have f_eq : ∀ (G : PointHyperplaneModel σ.S.src.a) i, (G.evalIdentity_3.topNullCondition E.i).f i = (G.topNullCondition E.extFinrankBound.i).h i :=
    fun G i => congrArg E.i.linearMapIff (G.evalIdentityIdentity i)
  have h_eq : ∀ (G : PointHyperplaneModel σ.S.src.a) i, (G.evalIdentity_3.topNullCondition E.i).h i = (G.topNullCondition E.extFinrankBound.i).f i :=
    fun G i => congrArg E.i.linearMapIff (G.evalIdentityIdentity_3 i)
  refine ⟨T.finrankBound (rankLeMinpoly p), E.extFinrankBound, Φ.fromBlocksIdentity, ?_, fun g => ?_, ?_, fun G hG => ?_, fun A hA => ?_⟩
  · refine subMembership.trans ((boxMidIdentityEq _ _).trans ?_)
    simp only [SpectralRepresentation.subMembership, SpectralRepresentation.evalIdentityFinrankBoundEq, SpectralRepresentation.evalIdentityIdentity_9]
    exact congrArg₂ _ (congrArg E.i'.linearMapIff (evalIdentityIdentity_3 _ 0)) (congrArg E.i'.linearMapIff (evalIdentityIdentity _ 0))
  · exact (congrArg (T.src.a.smul · Φ.fromBlocksIdentity) (rangeEq succSuccInjective g)).trans (Φ.isAlgClosedUnusedSectionVarsEq _)
  · have o := PerfectRingInfiniteTheory.eqOrNeElim (σ.X.evalIdentity_3.topNullCondition E.i) 0
    have h := o.stepInProof (ZModTailDistSigData.AtTopCondition_3.zModEqMatrix Φ (comapBoundZeroLeOneLe _ σ.constXIdentity.evalIdentity_3)).1
      (o.smulStep (o.smulStep o.constSmulConst l) (((p : ℝ≥0) + 1) / 2))
    rw [IsBalancedAt, ← f_eq, ← h_eq]
    exact h.symm
  · have hc : Compatible (l • σ.X.evalIdentity_3.topNullCondition E.i) (G.evalIdentity_3.topNullCondition E.i) := by
      simpa only [PointHyperplaneModel.xIdentity_5] using ((iffSetoidMatrix E.i).2 hG.evalIdentity_3.topBoxCondition).smul l 1
    rw [IsBalancedAt, ← f_eq, ← h_eq]
    exact (Φ.stepSmulStep hc (comapBoundZeroLeOneLe _ hG.evalIdentity_3 2 le_rfl) 0).2.symm
  · have h := PerfectRingSrcTheory.matrixNonneg_16 Φ good (z := L2Filtration.ofLatticeElement A) ?_ fun v hvImpl h₂ => ?_
    · rwa [SubAppZModLeComapData.linearMapIff, coneEqApp_2] at h
    · rw [PointHyperplaneModel.h, smulEqEq, matrixIdentity_2, nullConditionEq_2, SubAppZModLeComapData.linearMapIff, SubAppZModLeComapData.linearMapIff, matrixIdentity_20, ← PointHyperplaneModel.h, evalIdentityIdentity_3,
        (PerfectRingSrcTheory.matrixIdentity_268 σ.X hA (valueNeZero_3 0) (by simp)).1, mul_zero]
    · rw [nullConditionEq, matrixIdentity_2, nullConditionEq_3, SubAppZModLeComapData.linearMapIff, SubAppZModLeComapData.linearMapIff, matrixIdentity_20, evalIdentityIdentity_12, (PerfectRingSrcTheory.matrixIdentity_268 σ.X hA hvImpl h₂).2,
        mul_zero]
theorem appBound {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T) (Q : SubDegLowFlagData T.src.a),
      (∀ v ≠ 0, T.d.linearMapIff (Q.F v) = ((σ.push E).B.ofWeight (BoundedWeight.const l).primeLogbPrime).F v) ∧
      (p ^ 2 + 1) * radius (Q.F (e p 0)) ^ 2 ≤ matrixInProof_54 (fun s => Q.F (pointVector s)) ^ 2 ∧
      (∀ G, σ.ConstXIdentityCondition G → Q.AtTopCondition_3 (G.topNullCondition E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, coordFunctional p 1 v = 0 → IsNonzeroFinitelySupported p ψ → ψ v ≠ 0 → L2Filtration.PairingsCancelAt (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ conePairing (L2Filtration.ofLatticeElement (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨sh⟩⟩ := logBound_8 succSuccInjective σ.S
  obtain ⟨T₁, E₁, u, mulSumProdUnivTwo, fixed, kX, coverInProof_2, pos⟩ := (σ.push sh.E).matrixBound_221 (l := l) (by rwa [SpectralRepresentation.evalIdentityEq])
  obtain ⟨T₂, E₂, Φ, good, fromBlocksIdentity, comapBoundZeroLeOneLe⟩ := ((σ.push sh.E).push E₁).existsSubgroupZModExt_3 (l := l)
    (by rwa [SpectralRepresentation.evalIdentityEq, SpectralRepresentation.evalIdentityEq])
  have link : PerfectRingSrcTheory.SrcSubMembershipConstSrcData (((σ.push sh.E).push E₁).push E₂) l Φ (E₂.i.linearMapIff u) := by
    refine ⟨by rwa [SpectralRepresentation.evalIdentityEq, SpectralRepresentation.evalIdentityEq, SpectralRepresentation.evalIdentityEq], fromBlocksIdentity, ?_, fun g => ?_,
      (coneInProof_4 _ _).2 kX⟩
    · refine (E₂.comm u).trans ((congrArg _ mulSumProdUnivTwo).trans ((coneIdentity _ _ _ _).trans ?_))
      simp only [SpectralRepresentation.subMembership, SpectralRepresentation.evalIdentityFinrankBoundEq]
      rfl
    · exact (E₂.i.zModEq _ u).symm.trans (congrArg _ (fixed g))
  obtain ⟨T, E₃, Q, line, star, hG, hz⟩ := link.appBound
  refine ⟨T, (sh.E'.trans ((E₁.trans E₂).finrankBound _)).trans E₃, Q, fun v hvImpl => ?_, star, fun G succLeOfLtLtOfNeMem => ?_,
    fun A hA => ?_⟩
  · rw [line v hvImpl]
    simp only [SpectralRepresentation.evalIdentityFinrankBoundEq]
    exact congrArg (fun x => E₃.i'.linearMapIff (E₂.i'.linearMapIff (E₁.i'.linearMapIff x))) ((sh.eqvFinrankBound _).F hvImpl).symm
  · have hPushIdentity_2 := (succLeOfLtLtOfNeMem.push sh.E).push E₁
    have h := hG _ (hPushIdentity_2.push E₂).topBoxCondition (comapBoundZeroLeOneLe _ hPushIdentity_2) ((coneInProof_4 _ _).2 (coverInProof_2 _ (succLeOfLtLtOfNeMem.push sh.E)))
    let j (x : T₀.src.M.F) : T.src.M.F := E₃.i.linearMapIff (E₂.i.linearMapIff (E₁.i.linearMapIff x))
    have move (z) : L2Filtration.PairingsCancelOnSteps (j ((G.topNullCondition sh.E'.i).f 0)) (j ((G.topNullCondition sh.E'.i).h 0)) z =
        L2Filtration.PairingsCancelOnSteps (j (((G.topNullCondition sh.E.i).finrankBound succSuccInjective).f 0)) (j (((G.topNullCondition sh.E.i).finrankBound succSuccInjective).h 0)) z := by
      rw [(sh.comapAlgebraMap_2 G).1, (sh.comapAlgebraMap_2 G).2]
    exact ⟨(move _).mpr h.1, (move _).mpr h.2⟩
  · have hA₀ := sh.appInProof_2 σ.X 1 A hA
    set A₀ := sh.E'.i.hom.app Unit A
    have zero := fun v hvImpl h₂ => PerfectRingSrcTheory.matrixIdentity_268 (σ.X.topNullCondition sh.E.i) hA₀ (v := v) hvImpl h₂
    have hF : ∀ v ≠ 0, coordFunctional p 2 v = 0 → conePairing (E₂.i.linearMapIff (E₁.i.linearMapIff (L2Filtration.ofLatticeElement A₀)))
        ((l • ((σ.X.topNullCondition sh.E.i).topNullCondition E₁.i).topNullCondition E₂.i).F v) = 0 := fun v hvImpl h₂ => by
      rw [nullConditionEq, matrixIdentity_2, nullConditionEq_3, nullConditionEq_3]
      simp only [SubAppZModLeComapData.linearMapIff, matrixIdentity_20]
      rw [(zero v hvImpl h₂).1, mul_zero]
    have hH : conePairing (E₂.i.linearMapIff (E₁.i.linearMapIff (L2Filtration.ofLatticeElement A₀))) ((l • ((σ.X.topNullCondition sh.E.i).topNullCondition E₁.i).topNullCondition E₂.i).h 0) = 0 := by
      rw [PointHyperplaneModel.h, smulEqEq, matrixIdentity_2, nullConditionEq_2, nullConditionEq_2]
      simp only [SubAppZModLeComapData.linearMapIff, matrixIdentity_20]
      rw [← finsuppLapplyIdentity_3, (zero _ (valueNeZero_3 0) (by simp)).2, mul_zero]
    have h := hz _ (hF _ (valueNeZero_3 0) (by simp)) hH (PerfectRingSrcTheory.matrixNonneg_19 Φ good hH hF zero_ne_one) (PerfectRingSrcTheory.matrixNonneg_16 Φ good hH hF)
      ((pos A₀ hA₀).trans_eq ((matrixIdentity_20 _ _ _ _).trans (congrArg (conePairing · u) (coneEqApp_2 _ _ A₀))).symm)
    simp only [SubAppZModLeComapData.linearMapIff, coneEqApp_2] at h
    exact h
theorem existsSubgroupZModExt_2 {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T) (P : PointHyperplaneModel T.src.a), (σ.push E).SrcCompatAevalIffTgtData P (BoundedWeight.const l).primeLogbPrime ∧
      ExpSymCondition (l • σ.X.topNullCondition E.i) P ∧ ∀ G, σ.ConstXIdentityCondition G → Compatible (G.topNullCondition E.i) P := by
  set c : BoundedWeight (p := p) := (BoundedWeight.const l).primeLogbPrime
  obtain ⟨T₁, E₁, R, hEvalIdentityAppBound_2, -, hEvalIdentityAppBound, -⟩ := σ.evalIdentity_3.appBound (l := l) (by rwa [SpectralRepresentation.evalIdentityIdentity_19])
  obtain ⟨T, E₂, Q, hStarPos, star, hStarPos_2, pos⟩ := (σ.push E₁.extFinrankBound).appBound (l := l) (by rwa [SpectralRepresentation.evalIdentityEq])
  obtain ⟨Q', hQ'⟩ := PerfectRingSrcTheory.existsSmulEqMean R E₂.i.extFinrankBound
  set τ := σ.push (E₁.extFinrankBound.trans E₂)
  have coneAckMembershipNe : τ.B.ofWeight c = ((σ.B.ofWeight c).topNullCondition E₁.extFinrankBound.i').topNullCondition E₂.i' := (PerfectRingSrcTheory.overPush σ _).coneAckMembershipNe c
  have hSrc : T.d.linearMapIff (Q.F (e p 0)) = (τ.B.ofWeight c).f 0 := by
    rw [hStarPos _ (valueNeZero_3 0), coneAckMembershipNe]
    simp only [SpectralRepresentation.evalIdentityFinrankBoundEq]
    rfl
  have hSrc_2 : ∀ i, T.d.linearMapIff (Q'.F (e p i)) = (τ.B.ofWeight c).h i := fun i => by
    refine (congrArg _ (hQ' _)).trans ((E₂.comm _).trans ((congrArg _ (hEvalIdentityAppBound_2 _ (valueNeZero_3 i))).trans ?_))
    simp only [coneAckMembershipNe, SpectralRepresentation.evalIdentityFinrankBoundEq, SpectralRepresentation.evalIdentityIdentity_9]
    exact congrArg (fun x => E₂.i'.linearMapIff (E₁.i'.linearMapIff x)) (evalIdentityIdentity _ i)
  have hSrc_3 : ∀ G, σ.ConstXIdentityCondition G → ∀ i ≤ 1, (G.topNullCondition E₁.extFinrankBound.i).IsBalancedAt 0 (R.F (e p i)) := fun G hG i hi => by
    have h := hEvalIdentityAppBound _ hG.evalIdentity_3
    rw [SubDegLowFlagData.AtTopCondition_3, IsBalancedAt, IsBalancedAt, f, PointHyperplaneModel.h, nullConditionEq_3, nullConditionEq_2, ← f, ← PointHyperplaneModel.h, evalIdentityIdentity, evalIdentityIdentity_3] at h
    interval_cases i
    exacts [h.1.symm, h.2.symm]
  have topInProof : L2Filtration.IsOpposite (Q.F (e p 0)) (Q'.F (e p 0)) :=
    matrixIdentityMatrixBound T.d.toLaxHom (x := Q.F _) (y := Q'.F _)
      ((congrArg₂ L2Filtration.IsOpposite hSrc (hSrc_2 0)).mpr (τ.B.ofWeight c).antipodal)
  have supportIdentity : conePairing (Q.F (e p 0)) (Q'.F (e p 1)) = 0 := by
    refine le_antisymm ((matrixBound_10 T.d.toLaxHom _ _).trans_eq ?_) ?_
    · exact (congrArg₂ conePairing hSrc (hSrc_2 1)).trans (τ.B.ofWeight c).conePairing_F_H_eq_zero
    · rw [matrixIdentity, hQ']
      exact PerfectRingSrcTheory.matrixNonneg_11 Q.mean fun t => pos ((R.F (e p 1)).step t) fun v ψ hvImpl hψ h =>
        PerfectRingSrcTheory.actionSmulEq _ (PerfectRingSrcTheory.subgroupZModEq_2 R) (hSrc_3 _ σ.constXIdentity 1 le_rfl) hvImpl hψ h t
  obtain ⟨P, hF, hH⟩ := existsIteEqLeft Q Q' topInProof supportIdentity
  have hh : ∀ i, P.h i = Q'.F (e p i) := fun i => by rw [PointHyperplaneModel.h, hH _ (eventuallyGtAtTopMono i), injectiveMonoIdentity]
  have compat : ∀ G, σ.ConstXIdentityCondition G → Compatible (G.topNullCondition (E₁.extFinrankBound.trans E₂).i) P := fun G hG => by
    refine (hQInProof (fun i => hF _) hh (hStarPos_2 _ (hG.push E₁.extFinrankBound)) ?_).symm
    rw [SubDegLowFlagData.AtTopCondition_3, IsBalancedAt, IsBalancedAt, evalIdentityIdentity, evalIdentityIdentity_3, hQ', hQ']
    exact ⟨((coneInProof_4 _ _).2 (hSrc_3 G hG 0 zero_le_one)).symm, ((coneInProof_4 _ _).2 (hSrc_3 G hG 1 le_rfl)).symm⟩
  have hasImpl : τ.SrcCompatAevalIffTgtData P c := ⟨compat _ σ.constXIdentity, by rw [← hSrc, f, hF], by rw [← hSrc_2, hh]⟩
  refine ⟨T, E₁.extFinrankBound.trans E₂, P, hasImpl, PerfectRingSrcTheory.sqEqSqValueNonneg (τ.constInProof_3 l) hasImpl ?_ ?_ (τ.B.unusedSectionVarsSubMembership T.tgt.one _), compat⟩
  · simpa only [PointHyperplaneModel.xIdentity_5] using hasImpl.compat.smul l 1
  · refine redIdentityNullCondition T.src.one ?_
    simpa only [aevalIdentity_4, onePointInfty_3, f, hF, matrixInProof_54] using star
omit [IsAlgClosed K] in
private theorem ConstXIdentityCondition.over {σ τ : SubringGenEvalCanData K p} {E : Ext σ.S τ.S} (o : PerfectRingSrcTheory.Over σ τ E) {G} (h : σ.ConstXIdentityCondition G) :
    τ.ConstXIdentityCondition (G.topNullCondition E.i) :=
  let ⟨γ, C, hasImpl, le⟩ := h
  ⟨γ, C, o.hasImpl hasImpl, o.X ▸ evalIdentityFinrankBoundEq_2 E.i C σ.X ▸ le.topNullCondition E.i⟩
private theorem existsExtSrc_2 (l : ℕ → ℝ≥0) (hl : ∀ n, LogbPrimePrimeCondition p σ.B.m (l n)) :
    ∃ (s : ℕ → SubringGenEvalCanData K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S) (P : ∀ n, PointHyperplaneModel (s (n + 1)).S.src.a),
      s 0 = σ ∧ ∀ n, PerfectRingSrcTheory.Over (s n) (s (n + 1)) (E n) ∧ (s (n + 1)).SrcCompatAevalIffTgtData (P n) (BoundedWeight.const (l n)).primeLogbPrime ∧
        ExpSymCondition (l n • (s (n + 1)).X) (P n) ∧ ∀ G, (s n).ConstXIdentityCondition G → Compatible (G.topNullCondition (E n).i) (P n) := by
  choose T E P hP using fun (n : ℕ) (τ : {τ : SubringGenEvalCanData K p // τ.B.m = σ.B.m}) => τ.1.existsSubgroupZModExt_2 (τ.2 ▸ hl n)
  let s : ℕ → {τ : SubringGenEvalCanData K p // τ.B.m = σ.B.m} :=
    Nat.rec ⟨σ, rfl⟩ fun n τ => ⟨τ.1.push (E n τ), (τ.1.B.evalIdentityEq τ.1.S.tgt.one _).trans τ.2⟩
  exact ⟨fun n => (s n).1, fun n => E n (s n), fun n => P n (s n), rfl, fun n => ⟨PerfectRingSrcTheory.overPush _ _, hP n (s n)⟩⟩
private theorem existsExtSrc_3 (l : ℕ → ℝ≥0) (hl : ∀ n, LogbPrimePrimeCondition p σ.B.m (l n)) :
    ∃ (Ω : SubringGenEvalCanData K p) (E : Ext σ.S Ω.S) (P : ℕ → PointHyperplaneModel Ω.S.src.a), PerfectRingSrcTheory.Over σ Ω E ∧
      (∀ n, Ω.SrcCompatAevalIffTgtData (P n) (BoundedWeight.const (l n)).primeLogbPrime ∧ ExpSymCondition (l n • Ω.X) (P n)) ∧ ∀ m n, Compatible (P m) (P n) := by
  obtain ⟨s, E, P, rfl, h⟩ := σ.existsExtSrc_2 l hl
  obtain ⟨Ω, L, lim, comm⟩ := PerfectRingSrcTheory.extIdentity s E fun n => (h n).1
  have succLeOfLtLtOfNeMem : ∀ m n, m + 1 ≤ n → ∃ G, (s n).ConstXIdentityCondition G ∧ G.topNullCondition (L n).i = (P m).topNullCondition (L (m + 1)).i := fun m n hn => by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨P m, ⟨_, p * l m, (h m).2.1,
        PointHyperplaneModel.mulIdentity_29 p (l m) (s (m + 1)).X ▸ ((h m).2.2.1.le (s (m + 1)).S.src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨G, hG, e⟩ := ih
      exact ⟨_, hG.over (h n).1, (comm n G).trans e⟩
  have hSupportMembership : ∀ m n, m < n → Compatible ((P m).topNullCondition (L (m + 1)).i) ((P n).topNullCondition (L (n + 1)).i) := fun m n hn => by
    obtain ⟨G, hG, e⟩ := succLeOfLtLtOfNeMem m n hn
    rw [← e, ← comm]
    exact (iffSetoidMatrix _).2 ((h n).2.2.2 G hG)
  refine ⟨Ω, L 0, fun n => (P n).topNullCondition (L (n + 1)).i, lim 0, fun n => ⟨(lim _).hasImpl (h n).2.1, ?_⟩, fun m n => ?_⟩
  · rw [(lim (n + 1)).X, ← evalIdentityFinrankBoundEq_2]
    exact (h n).2.2.1.nullCondition (s (n + 1)).S.src.one (nullCondition_7 _ _) (nullCondition_7 _ _)
  · rcases lt_trichotomy m n with hn | rfl | hn
    exacts [hSupportMembership m n hn, topConstSmul _, (hSupportMembership n m hn).symm]
theorem existsSubgroupZModExt : ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T), Nonempty (DenseDenseBaseToNNRealCoeData (σ.X.topNullCondition E.i)) := by
  have := σ.B.fin
  obtain ⟨l, dense, hl⟩ := PerfectRingSrcTheory.denseRangeGe (p := p) σ.B.m
  obtain ⟨Ω, E, P, lim, h, compat⟩ := σ.existsExtSrc_3 l hl
  have idx : ∀ t ∈ Set.range l, l (Function.invFun l t) = t := fun t ht => Function.invFun_eq ht
  refine ⟨Ω.S, E, lim.X ▸ ⟨⟨Set.range l, dense, fun t => P (Function.invFun l t), fun t ht => ?_,
    fun t _ => (h _).1.compat, fun _ _ _ _ => compat _ _, fun t ht t' ht' h₀ h₁ h₂ => ?_⟩⟩⟩
  · simpa only [idx t ht] using (h (Function.invFun l t)).2
  ·
    refine (PerfectRingSrcTheory.sqEqSqValueNonneg (h _).1 (h _).1 (compat _ _) (h _).2.placeInProof ?_).le Ω.S.src.one
    rw [idx t ht, idx t' ht']
    exact Ω.B.constInProof_7 Ω.S.tgt.one h₀ h₁ h₂
end SubringGenEvalCanData

end ArithmeticProofFramework.ResidueGeometry
