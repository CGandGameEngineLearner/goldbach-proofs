module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TgtSrc
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.ElimInrLeMatrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.FinrankBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.CNonpos
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.IcoIsAlgClosed

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open PointHyperplaneModel PerfectRingSigTheory PerfectRingInfiniteTheory
theorem valuationConditionLeMatrix (S : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) {X : PointHyperplaneModel S.src.a} {X' : PointHyperplaneModel S.tgt.a} (hX : S.d.NullCondition X X')
    (z : S.tgt.M.F) (hz : L2Filtration.PairingsCancelOnSteps X'.V X'.V' z) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext S T) (Φ : ZModTailDistSigData (X.topNullCondition E.i) 0) (Ψ : ZModTailDistSigData (X.topNullCondition E.i).evalIdentity_3 0), Φ.ValuationCondition E.i ∧
      conePairing (T.d.linearMapIff (T.src.a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) (E.i'.linearMapIff z) ≤ conePairing (T.d.linearMapIff Φ.sig) (E.i'.linearMapIff z) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    elimInrLeMatrix S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := existsDiagAct (Ultrafilter.of atTop : Ultrafilter ℕ) S
  obtain ⟨Φ', -, ⟨hIdealIdentityIdentity, hConeEquivFrame⟩, -, pos', var'⟩ := ZModTailDistSigData.existsLimSig E hε Φ
  obtain ⟨Ψ₁, -, ⟨hFinrankBoundEvalIdentity, hMeanEqIdentity⟩, -⟩ := ZModTailDistSigData.existsLimSig (E.finrankBound (rankLeMinpoly p)) (X := X.evalIdentity_3) hε Ψ
  obtain ⟨toAffinePoint_50, hSigIdentity_3, -⟩ := sigIdentity_3 (evalIdentityIdentity_18 E.i X) Ψ₁
  refine ⟨T, E.toExt, Φ', toAffinePoint_50, ⟨fun Z => pos' Z fun n => pos n Z, fun Y => var' Y fun n => var n Y⟩, ?_⟩
  have hValuationPrimesIdentity : valuationPrimes (Ultrafilter.of atTop) fun n => S.src.a.smul (subgroupZMod_5 p 0 1) (Ψ n).sig :=
    hFinrankBoundEvalIdentity.valuationToNNRealCoe fun n => by rw [Action.smul, FiniteMassSubmoduleSystem.mapFiltration, L2Filtration.stepIdentityEq]
  have lim : ∀ {x : ℕ → S.src.M.F}, valuationPrimes (Ultrafilter.of atTop) x → Tendsto (fun n => conePairing (S.d.linearMapIff (x n)) z)
      (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (conePairing (T.d.linearMapIff (E.U.lim x)) (E.i'.linearMapIff z))) := fun hx => by
    rw [E.limIdentity_5 hx, E.limIdentity_4]
    exact E.U'.tendstoGtLim (fun _ => S.tgt.one) (hx.valuationToNNRealCoe fun n => matrixAntisymmEq_2 _ _) (valuationPrimes.const z)
  have h := le_of_tendsto_of_tendsto' ((lim hValuationPrimesIdentity).sub hε) (lim hIdealIdentityIdentity) le
  rwa [sub_zero, ← E.srcEqLim _ hFinrankBoundEvalIdentity, ← hConeEquivFrame, ← show toAffinePoint_50.sig = E.U.lim _ from hSigIdentity_3.trans hMeanEqIdentity] at h
namespace SubringGenEvalCanData
variable (σ : SubringGenEvalCanData K p)
theorem powIdentity_51 {Y γ} (h : σ.SrcCompatAevalIffTgtData Y γ) : Y.S ^ 2 = γ.measureLogbPrime σ.B.m := by
  obtain ⟨T, E, Φ, -, good, -⟩ := valuationConditionLeMatrix σ.S h.aevalIff_3 0
    (((σ.B.ofWeight γ).zeroNeOneSub.sEqStep _).2 (by rw [matrixEqZero_2, matrixEqZero_2, add_zero]))
  have h₁ := (σ.push E).tendstoAtTop_4 (h.push E) Φ
    (valueNonpos_11 (sumMatrixInl (h.push E).compat (good.1 (σ.X.f 2)) (good.1 (σ.X.h 2))))
  rwa [starIdentityConeIdentityEq σ.S.src.one, SpectralRepresentation.evalIdentityEq] at h₁
private theorem subMembershipIdentity_20 {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) (Φ : ZModTailDistSigData (l • σ.X) 0) (Ψ : ZModTailDistSigData (l • σ.evalIdentity_3.X) 0)
    (h : conePairing (σ.S.d.linearMapIff (σ.S.src.a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) (σ.B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0) ≤
      conePairing (σ.S.d.linearMapIff Φ.sig) (σ.B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0)) :
    σ.S.d.linearMapIff Φ.fromBlocksIdentity = σ.B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0 := by
  set γ : BoundedWeight (p := p) := .const l
  obtain ⟨n₁, -, -, e₁, k₁⟩ := σ.evalRingHomIdentity hl Φ
  obtain ⟨-, -, -, e₂, k₂⟩ := σ.evalIdentity_3.evalRingHomIdentity (by rwa [SpectralRepresentation.evalIdentityIdentity_19]) Ψ
  have flip : ∀ δ δ', σ.evalIdentity_3.B.subMembership δ δ' 1 = σ.B.subMembership δ' δ 1 := fun δ δ' => by
    rw [SpectralRepresentation.subMembership, SpectralRepresentation.evalIdentityIdentity_9, SpectralRepresentation.evalIdentityIdentity_9, evalIdentityIdentity, evalIdentityIdentity_3, boxMidIdentityEq, SpectralRepresentation.subMembership]
  have h₁ : conePairing (σ.S.d.linearMapIff Ψ.fromBlocksIdentity) (σ.B.subMembership γ.smulLogbPrime γ.logbPrimeSmul 1) = 0 :=
    flip _ _ ▸ (NegZeroBoxCondition.subMembership (fun δ => k₂ δ 1 le_rfl) γ.logbPrimeSmul γ.smulLogbPrime).2
  have h₂ : radius (σ.B.subMembership γ.smulLogbPrime γ.logbPrimeSmul 0) ^ 2 ≤
      conePairing (σ.S.d.linearMapIff (σ.S.src.a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) (σ.B.subMembership γ.smulLogbPrime γ.logbPrimeSmul 0) := by
    rw [σ.S.d.zModEq, ← existsReflToRingEquiv, matrixIdentity_104, coneIdentityActIdentityEq_2, show σ.S.d.linearMapIff Ψ.sig = _ from e₂, flip, matrixIdentity, ← matrixEqPow]
    exact (zero_add _).ge.trans ((add_le_add_left ((matrixIdentity _ _).trans h₁).ge _).trans (matrixBound _ _ _))
  obtain ⟨k₃, h₃⟩ := (subMembership_13 σ.B γ.smulLogbPrime γ.logbPrimeSmul zero_ne_one).subMembership γ.logbPrimeSmul γ.smulLogbPrime
  rw [e₁, matrixIdentity (_ ⊞₂ _), (σ.B.subMembership_7 _ _ 1).matrixBound (NegZeroBoxCondition.subMembership (fun δ => k₁ δ 1 le_rfl) _ _).1 k₃, h₃, add_zero,
    matrixIdentity _ (σ.S.d.linearMapIff Φ.fromBlocksIdentity)] at h
  refine xEqY (le_of_eq ?_) (h₂.trans h)
  rw [ZModSubAppLeComapData.linearMapIff, matrixIdentityLipschitzWithEq, n₁, σ.powIdentity_51 (σ.constInProof_3 l), ← (σ.B.subMembership_7 _ _ 0).addMonoidAlgebraEqSupport,
    σ.B.subMembershipIdentity_10 σ.S.tgt.one]
theorem valuationConditionEqPush {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) :
    ∃ (T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)) (E : Ext σ.S T) (Φ : ZModTailDistSigData ((l • σ.X).topNullCondition E.i) 0), Φ.ValuationCondition E.i ∧
      T.d.linearMapIff Φ.fromBlocksIdentity = (σ.push E).B.subMembership (BoundedWeight.const l).smulLogbPrime (BoundedWeight.const l).logbPrimeSmul 0 := by
  set γ : BoundedWeight (p := p) := .const l
  have keep := fun δ => (σ.B.topBoxCondition δ γ).setoidInProof_5
  have hz : L2Filtration.PairingsCancelOnSteps (σ.B.ofWeight γ).V (σ.B.ofWeight γ).V' (σ.B.subMembership γ.smulLogbPrime γ.logbPrimeSmul 0) := (σ.B.ofWeight γ).zeroNeOneSub.stepInProof
    (by simpa only [PerfectRingOnePointTheory.zModIdentity_16] using (keep γ.smulLogbPrime (0 : ZMod p)).2.1) (keep γ.logbPrimeSmul OnePoint.infty).2.2
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := valuationConditionLeMatrix σ.S (σ.constInProof_3 l).aevalIff_3 _ hz
  obtain ⟨Φ', hMvPolynomialAeval, hTendstoIffDistTendstoZero⟩ := sigIdentity_3 (evalIdentityFinrankBoundEq_2 E.i l σ.X) Φ
  obtain ⟨toAffinePoint_50, insertSubring, -⟩ := sigIdentity_3 ((congrArg PointHyperplaneModel.evalIdentity_3 (evalIdentityFinrankBoundEq_2 E.i l σ.X)).trans (evalIdentityIdentity_6 l _)) Ψ
  have subMembership : (σ.push E).B.subMembership γ.smulLogbPrime γ.logbPrimeSmul 0 = E.i'.linearMapIff (σ.B.subMembership γ.smulLogbPrime γ.logbPrimeSmul 0) := by
    rw [SpectralRepresentation.subMembership, SpectralRepresentation.evalIdentityFinrankBoundEq, SpectralRepresentation.evalIdentityFinrankBoundEq]
    exact (coneIdentity _ _ _ _).symm
  refine ⟨T, E, Φ, good, hTendstoIffDistTendstoZero ▸ (σ.push E).subMembershipIdentity_20 (by rwa [SpectralRepresentation.evalIdentityEq]) Φ' toAffinePoint_50 ?_⟩
  rwa [subMembership, hMvPolynomialAeval, insertSubring]
private theorem genEqAeval {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.SrcCompatAevalIffTgtData G γ) {C : ℝ≥0} (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, IsBoxSum (l • σ.X) (ε • G) Y₁ ∧ IsBoxSum (ε • G) Y₂ (l • σ.X) ∧
      σ.SrcCompatAevalIffTgtData Y₁ ((BoundedWeight.const l).add (γ.smul ε)) ∧ σ.SrcCompatAevalIffTgtData Y₂ ((BoundedWeight.const l).logbPrime (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := PerfectRingOnePointTheory.ptsLeEval γ
  have small : ∀ c : ℝ≥0, ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ε * c ≤ l := fun c =>
    (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const hl).filter_mono nhdsWithin_le_nhds
  filter_upwards [small C, small R] with ε h₁ h₂
  have cG : Compatible (ε • G) σ.X := by simpa only [PointHyperplaneModel.xIdentity_5] using h.compat.symm.smul ε 1
  have mvPolynomialBound_4 := (σ.constInProof_3 l).compat.symm
  have c := h.compat.smul l ε
  have hNullConditionEqAevalIff : σ.S.d.NullCondition (ε • G) (σ.B.ofWeight (γ.smul ε)) := (h.aevalIff_3.smul ε).congr ⟨rfl, rfl⟩
    ⟨(σ.B.smul ε γ _ fun _ => rfl).1.symm, (σ.B.smul ε γ _ fun _ => rfl).2.symm⟩
  have le := hG.smul ε
  rw [PointHyperplaneModel.mulIdentity_29] at le
  obtain ⟨Y₂, s₂⟩ := le.trans (actSmul σ.X h₁) c.symm
  exact ⟨_, Y₂, boxConditionBox c, s₂, ⟨((boxConditionBox c).topBoxCondition mvPolynomialBound_4 cG).symm,
      (σ.constInProof_3 l).aevalIff_3.mprInProof hNullConditionEqAevalIff (boxConditionBox c) (σ.B.add _ _ _ fun _ => rfl)⟩, (s₂.topBoxCondition_2 cG mvPolynomialBound_4).symm,
    hNullConditionEqAevalIff.differentiableGtEval (σ.constInProof_3 l).aevalIff_3 s₂ (PerfectRingOnePointTheory.icoBoxCondition σ.B fun μ hμ =>
      (add_tsub_cancel_of_le ((mul_le_mul_right (hR μ hμ) ε).trans h₂)).symm)⟩
theorem finSrc {l : ℝ≥0} (hl : LogbPrimePrimeCondition p σ.B.m l) {G γ} (h : σ.SrcCompatAevalIffTgtData G γ) {C : ℝ≥0} (hG : Le G (C • σ.X))
    {N : FiniteMassSubmoduleSystem.{0} K} {a' : Action (eventuallyFixingGL p) N} (i : SubAppZModLeComapData σ.S.src.a a') (Φ : ZModTailDistSigData ((l • σ.X).topNullCondition i) 0) (hΦ : Φ.ValuationCondition i) :
    Φ.AtTopCondition_3 (G.topNullCondition i) 0 := by
  have := σ.B.fin
  have hN : N.mass = 1 := (subAppEq_2 i.valueNonnegPolynomialLe.toLaxHom).trans σ.S.src.one
  have c : Compatible (G.topNullCondition i) ((l • σ.X).topNullCondition i) :=
    (iffSetoidMatrix i).2 (by simpa only [PointHyperplaneModel.xIdentity_5] using h.compat.symm.smul 1 l)
  have h₀ : polynomialMvPolynomial_2 ((G.topNullCondition i).f 0) ((G.topNullCondition i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_mul_nonpos_right (cNonpos (D := 4 * ((p + 1) * radius ((G.topNullCondition i).f 0)) ^ 2)
      (tendstoConst σ.B.m σ.B.supp hl γ) ?_) (show (0 : ℝ) < 2 * (p + 1) by positivity)
    filter_upwards [σ.genEqAeval hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have le := powBoundInProof_319 hN (boxCondition_10 s₁ i) (boxCondition_10 s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [starIdentityConeIdentityEq σ.S.src.one, starIdentityConeIdentityEq σ.S.src.one, starIdentityConeIdentityEq σ.S.src.one, σ.powIdentity_51 h₁, σ.powIdentity_51 h₂, σ.powIdentity_51 (σ.constInProof_3 l),
      evalIdentityFinrankBoundEq_2 i ε, polynomialMvPolynomial_2, f, PointHyperplaneModel.h, nullConditionEq, smulEqEq, matrixIdentity_2, matrixIdentity_2, valuationIdentity_3] at le
    rw [polynomialMvPolynomial_2]
    linarith
  have hV : L2Filtration.PairingsCancelOnSteps (G.topNullCondition i).V (G.topNullCondition i).V' Φ.H₀ :=
    sumMatrixStep c ((nullConditionEq_4 G i).1 ▸ hΦ.1 _) ((nullConditionEq_4 G i).2 ▸ hΦ.1 _)
  intro j hj
  interval_cases j
  · exact h₀
  · exact valueNonpos_11 (matrixBoundMatrix ((eqOrNeElim _ 0).comapBoundHA (neg_nonpos.1 h₀)) hV)
  · exact valueNonpos_11 (sumMatrixInl c (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2)))
end SubringGenEvalCanData

end ArithmeticProofFramework.ResidueGeometry
