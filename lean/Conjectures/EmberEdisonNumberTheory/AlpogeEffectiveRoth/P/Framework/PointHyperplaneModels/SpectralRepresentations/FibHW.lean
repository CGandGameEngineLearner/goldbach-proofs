module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.ArithmeticAllDegreesFormCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.Linar

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X G L P R T T' W : PointHyperplaneModel a} {η : MonotoneCharZeroCondition p M}

structure submoduleInProof_80 (L G : PointHyperplaneModel a) (η : MonotoneCharZeroCondition p M) : Prop where
  fin : η.MatrixSubmonoidEndCondition
  powEqFinrank : radius η ^ 2 = pairing G G / 2
  fib : ∀ s, η.ringHomBound (onePointEmbedding p s) = G.pointFiltration s
  deg : ∀ Z, Compatible Z L → asIdealEqP Z η = (p - 1) * pairing L G / 2 - (p + 1) * submonoidInProof_7 Z L G

theorem ArithmeticAllDegreesFormCondition_28.submoduleInProof_307 (h : ArithmeticAllDegreesFormCondition_28 L G η) : submoduleInProof_80 L G η := ⟨h.fin, h.powEqFinrank, h.ringHomBound, fun _ => h.finsuppIdentity_4⟩

theorem submoduleInProof_80.smul (h : submoduleInProof_80 L G η) (t : ℝ≥0) : submoduleInProof_80 L (t • G) (t • η) where
  fin := h.fin.smul t
  powEqFinrank := by rw [valuationIdentity_3, mul_pow, h.powEqFinrank, mulIdentity_323]; ring
  fib s := by rw [submonoidEnd.matrixMatrixIdentityEq, h.fib, smulEqSetoid]
  deg Z hZImpl := by
    have h₁ : CosSinDistCondition.asIdealEqP Z (t • η) = t * CosSinDistCondition.asIdealEqP Z η := submonoidEnd.mulIdentity_38 _ _ _ _
    rw [h₁, h.deg Z hZImpl, mulIdentity_86, submonoidIdentity_5]
    ring

theorem submoduleGtSetoid (hL : L.IsStarExtremal) {c : ℝ≥0} (hG : Le G (c • L)) : ∃ η : MonotoneCharZeroCondition p M, submoduleInProof_80 L G η := by
  have hc : c + 1 ≠ 0 := by positivity
  have h₁ : Le G ((c + 1) • L) :=
    hG.trans (actSmul L le_self_add) (boxCondition (mulIdentityPowEqZeroIff hG) _)
  have h₂ := h₁.smul (c + 1)⁻¹
  rw [aIdentity_27 hc] at h₂
  obtain ⟨B, hB⟩ := h₂
  obtain ⟨w, hw, -⟩ := polynomialEqZero_2 hL
  exact ⟨_, by simpa only [aIdentity_36 hc] using (finBox hw hB OnePoint.infty).submoduleInProof_307.smul (c + 1)⟩

variable [IsAlgClosed K] (hM : M.mass = 1)
include hM

theorem mulLeSubmonoid (hR : R.IsStarExtremal) (hP : P.IsStarExtremal) (hPR : Compatible P R) {c : ℝ≥0} (hG : Le G (c • R)) :
    (p - 1) * pairing R G / 2 ≤ submonoidInProof_7 ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := submoduleGtSetoid hR hG
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  have h₁ := finrankPos ((2 / ((p : ℝ≥0) + 1)) • P) hη.fin
  rw [iffDistEqZeroDistIdentity.1 ((powEqCard _).trans (hP.addEqZero_2 hM)), matrixEqZero, hη.deg _ (xIdentitySmul hPR _)] at h₁
  have h₂ := submonoidIdentity_4 ((p : ℝ≥0) + 1) ((2 / ((p : ℝ≥0) + 1)) • P) R G
  rw [PointHyperplaneModel.mulIdentity_29, mul_div_cancel₀ _ hk] at h₂
  rw [h₂]
  push_cast
  linarith

omit [IsAlgClosed K] hM in
theorem powLeSubmonoid (hR : R.IsStarExtremal) (h : Compatible X R) : X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * submonoidInProof_7 X R R +
    2 * ((p + 1) * dist (X.pointFiltration OnePoint.infty) (R.pointFiltration OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := polynomialEqZero_2 hR
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hdegImpl : ∀ Z : PointHyperplaneModel a, asIdealEqP Z (aevalEqAlgebraMap R) = (p - 1) * asIdealEqP Z w := fun Z => by
    have h₁ : asIdealEqP Z (((p : ℝ≥0) - 1) • w) = ((p : ℝ≥0) - 1 : ℝ≥0) * asIdealEqP Z w := submonoidEnd.mulIdentity_38 _ _ _ _
    rw [← hw', h₁, NNReal.coe_sub hp]
    simp
  have h₁ := powLeDist_2 h
  rw [hdegImpl, hdegImpl, hw.finsuppIdentity_4 h, hw.finsuppIdentity_4 R.topConstSmul, submonoidEqSub (Le.reflImpl R) R.topConstSmul R.topConstSmul] at h₁
  linarith

section ClsPrimesCondition
variable (hc : Compatible T T') (hW : IsBoxSum (((p : ℝ≥0) + 1) • G) T' W) (hW' : IsBoxSum ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem hWInProof_3 : Compatible G T ∧ Compatible G T' := by
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  exact ⟨aIdentity_41 hk (hW.symm.topBoxCondition_2 hc.symm (hCInProof hW')), aIdentity_41 hk hW.1⟩

omit hc in
theorem addIdentity_523 {Z : PointHyperplaneModel a} (hG : Compatible G Z) (hL : Compatible L Z) (hT : Compatible T Z) (hT' : Compatible T' Z) :
    (p + 1) * pairing G Z + pairing T' Z = 2 * pairing L Z + pairing T Z := by
  have h₁ := hW.tendstoGtAtTop_4 (xIdentitySmul hG _) hT'
  have h₂ := hW'.tendstoGtAtTop_4 (xIdentitySmul hL _) hT
  rw [mulIdentity_49] at h₁ h₂
  push_cast at h₁ h₂
  linarith
end ClsPrimesCondition

theorem starEqSetoid (hL : L.IsStarExtremal) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {c : ℝ≥0} (hT : Le T (c • L))
    (hT' : Le T' (c • L)) (hc : Compatible T T') (h0 : pairing T T' = 0) (hW : IsBoxSum (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : IsBoxSum ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (onePointEmbedding p s) = T.pointFiltration s ⊞₂ T'.pointFiltration s := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨hGT, hHW_8⟩ := hWInProof_3 hc hW hW'
  have logMax_19 := h₁.topBoxCondition
  have hLogBound_47 := (mulIdentityPowEqZeroIff hT).symm
  have hHTIdentity_3 := (mulIdentityPowEqZeroIff hT').symm
  have hDLeG := addIdentity_523 hW hW' G.topConstSmul logMax_19.symm hGT.symm hHW_8.symm
  have eL := addIdentity_523 hW hW' logMax_19 L.topConstSmul hLogBound_47.symm hHTIdentity_3.symm
  have eT := addIdentity_523 hW hW' hGT hLogBound_47 T.topConstSmul hc.symm
  have hAlgebraMapIdentity_101 := addIdentity_523 hW hW' hHW_8 hHTIdentity_3 hc T'.topConstSmul
  rw [matrixIdentityEq_4 T' T, h0] at eT
  rw [h0] at hAlgebraMapIdentity_101
  obtain ⟨ξ, hξ⟩ := submoduleGtSetoid hL hT
  have finiteIndexInProof_24 : asIdealEqP G ξ = pairing T T / 2 := by
    rw [hξ.deg G logMax_19, submonoidIdentity, submonoidEqSub h₁ hGT hLogBound_47]
    linarith
  have hL' : ((p : ℝ≥0)⁻¹ • L).IsStarExtremal := by simpa only [zpow_neg_one] using hL.powGe_2 hM (-1)
  have h₂' : Le ((p : ℝ≥0)⁻¹ • L) G := by simpa only [aIdentity_27 hp] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨finiteIndexInProof, hAevalIffEval⟩ := submoduleGtSetoid (G := T') (c := c * p) hL' (by rwa [← PointHyperplaneModel.mulIdentity_29, aIdentity_36 hp])
  have hFiniteIndexIdentity_4 : asIdealEqP G finiteIndexInProof = pairing T' T' / 2 := by
    rw [hAevalIffEval.deg G h₂'.topBoxCondition.symm, submonoidEqSub h₂' (xIdentitySmul hHTIdentity_3 _) hHW_8, mulIdentity_49]
    have : pairing T' T' = 2 * pairing L T' - (p + 1) * pairing G T' := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  have hdegImpl : asIdealEqP G ξ + asIdealEqP G finiteIndexInProof ≤ asIdealEqP G (ξ ⊞₂ finiteIndexInProof) := submonoidEnd.addBound_18 _ _ hξ.fin hAevalIffEval.fin
  have hip : conePairing ξ finiteIndexInProof ≤ 0 := by
    simpa only [hξ.fib, hAevalIffEval.fib, matrixIdentity_193 hc, h0, zero_div] using submonoidEnd.matrixBound_5 ξ finiteIndexInProof (onePointEmbedding p s)
  have sqrtLog_7 := powEqMatrix ξ finiteIndexInProof
  rw [hξ.powEqFinrank, hAevalIffEval.powEqFinrank] at sqrtLog_7
  have hS : G.S ^ 2 ≤ pairing T T / 2 + pairing T' T' / 2 := by
    have h₃ : G.S ^ 2 ≤ completionIdentity G L ^ 2 := pow_le_pow_left₀ (valueNonneg _) (completionIdentityBound hM G hL) 2
    rw [completionIdentityEqPow logMax_19, ← tendstoGtAtTop_9, ← tendstoGtAtTop_9] at h₃
    rw [matrixIdentityEq_4 T' G, matrixIdentityEq_4 L G, matrixIdentityEq_4 T G] at hDLeG
    rw [matrixIdentityEq_4 T' L, matrixIdentityEq_4 T L] at eL
    nlinarith
  have hh : ξ ⊞₂ finiteIndexInProof = aevalEqAlgebraMap G := (univLab G).sIdentity_3 (hξ.fin.box hAevalIffEval.fin) (by
    change _ ≤ 2 * asIdealEqP G (ξ ⊞₂ finiteIndexInProof) - _
    rw [powEqCard]
    linarith)
  have hCoeffEqBy_4 : 0 ≤ conePairing ξ finiteIndexInProof := by
    rw [hh, powIdentity_55] at hdegImpl
    rw [hh, powEqCard] at sqrtLog_7
    linarith
  rw [← starIdentity_7, ← hh, submonoidEnd.antisymmMatrixBoundEq_2, hξ.fib, hAevalIffEval.fib]
  rwa [hξ.fib, hAevalIffEval.fib, matrixIdentity_193 hc, h0, zero_div]

end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
