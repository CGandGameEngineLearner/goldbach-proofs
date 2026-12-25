module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.OnePointInfty

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {G B L Z : PointHyperplaneModel a} {w η : MonotoneCharZeroCondition p M}

structure ArithmeticAllDegreesFormCondition_28 (L G : PointHyperplaneModel a) (η : MonotoneCharZeroCondition p M) : Prop where
  fin : η.MatrixSubmonoidEndCondition
  powEqFinrank : radius η ^ 2 = pairing G G / 2
  full : ∀ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (G.pointFiltration s) η = pairing G G / 2
  con : ∀ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (L.pointFiltration s) η = pairing L G / 2
  dg : η.ringHomEqSupport = pairing L G

namespace ArithmeticAllDegreesFormCondition_28

theorem fieldIdentity (h : ArithmeticAllDegreesFormCondition_28 L G η) {s t u} (hst : s ≠ t) (hsuImpl : s ≠ u) (htu : t ≠ u) :
    Frame η (onePointEmbedding p s) (onePointEmbedding p t) (onePointEmbedding p u) (L.pointFiltration s) (L.pointFiltration t) (G.pointFiltration u) where
  differentiableOnIdentity := (onePointEmbedding p).injective.ne hst
  ac := (onePointEmbedding p).injective.ne hsuImpl
  toAffinePoint := (onePointEmbedding p).injective.ne htu
  topInProof := L.setoidInProof_4 hst
  fin := h.fin
  dg := by rw [h.con, h.con, h.dg, add_halves]
  full := by rw [setoidEqPow, h.powEqFinrank, h.full, two_mul]

theorem ringHomBound (h : ArithmeticAllDegreesFormCondition_28 L G η) (s) : η.ringHomBound (onePointEmbedding p s) = G.pointFiltration s :=
  zIdentity_19 (by rw [setoidEqPow, h.powEqFinrank, h.full, two_mul])

theorem subIdentity_13 (h : ArithmeticAllDegreesFormCondition_28 L G η) (hZImpl : Compatible Z L) (s) :
    submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (Z.pointFiltration s) η = pairing L G / 2 - submonoidInProof_7 Z L G := by
  obtain ⟨t, u, hst, hsuImpl, htu⟩ := encodeIff s
  rw [(h.fieldIdentity hst hsuImpl htu).subIdentity_13 (setoidInProof_6 hZImpl hst), h.con, submonoidEqMatrix Z L G hst hsuImpl htu]
  ring

theorem finsuppIdentity_4 (h : ArithmeticAllDegreesFormCondition_28 L G η) (hZImpl : Compatible Z L) :
    asIdealEqP Z η = (p - 1) * pairing L G / 2 - (p + 1) * submonoidInProof_7 Z L G := by
  simp only [CosSinDistCondition.finsuppIdentity_4, h.subIdentity_13 hZImpl, coeffEqRange, h.dg]
  ring
end ArithmeticAllDegreesFormCondition_28

theorem mulIdentity_709 {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n) (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have h₁ : ∀ s, x s = n := fun s => by
    obtain ⟨t, u, hst, hsuImpl, htu⟩ := encodeIff s
    have h₂ : ∑ v ∈ {s, t, u}, (n - x v) ≤ ∑ v, (n - x v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hst, hsuImpl]), Finset.sum_pair htu, Finset.sum_sub_distrib, coeffEqRange] at h₂
    linarith [hD t u htu, hx s]
  obtain ⟨t, u, hst, -, -⟩ := encodeIff (OnePoint.infty : OnePoint (ZMod p))
  have h₃ := hD _ _ hst
  simp only [h₁, coeffEqRange] at h h₃
  exact ⟨h₁, by linarith⟩

theorem polynomialEqZero_2 (hL : L.IsStarExtremal) : ∃ w : MonotoneCharZeroCondition p M, ArithmeticAllDegreesFormCondition_28 L L w ∧ ((p : ℝ≥0) - 1) • w = aevalEqAlgebraMap L := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hm : ((p : ℝ≥0) - 1) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hm' : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by rw [NNReal.coe_sub hp.le]; simp
  have hp' : (p : ℝ) - 1 ≠ 0 := by rw [← hm']; exact_mod_cast hm
  set w : MonotoneCharZeroCondition p M := ((p : ℝ≥0) - 1)⁻¹ • aevalEqAlgebraMap L with hw
  have hS : L.S = (p - 1) * radius (L.pointFiltration OnePoint.infty) := hL
  have hfin : w.MatrixSubmonoidEndCondition := (univLab L).fin.smul _
  have sqrtLog_7 : radius w ^ 2 = pairing L L / 2 := by
    rw [hw, valuationIdentity_3, powEqCard, hS, NNReal.coe_inv, hm', inv_mul_cancel_left₀ hp', setoidEqPow]
  have hdegImpl : asIdealEqP L w = (p - 1) * (pairing L L / 2) := by
    have h₁ : asIdealEqP L w = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * asIdealEqP L (aevalEqAlgebraMap L) := submonoidEnd.mulIdentity_38 _ _ _ _
    rw [h₁, powIdentity_55, hS, mul_pow, setoidEqPow, NNReal.coe_inv, hm']
    field_simp
  rw [finsuppIdentity_4] at hdegImpl
  obtain ⟨h₁, h₂⟩ := mulIdentity_709 (x := fun s => submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (L.pointFiltration s) w) (n := pairing L L / 2) (D := w.ringHomEqSupport)
    (fun s => by
      have := submonoidEndLePow (onePointEmbedding p s) (L.pointFiltration s) w
      rw [setoidEqPow, sqrtLog_7] at this
      linarith)
    (fun s t hst => submonoidEndBound_10 ((onePointEmbedding p).injective.ne hst) (L.setoidInProof_4 hst) hfin) hdegImpl.ge
  exact ⟨w, ⟨hfin, sqrtLog_7, h₁, h₁, by linarith⟩, by rw [hw, ← mul_smul, mul_inv_cancel₀ hm, _root_.one_smul]⟩

section
variable (hw : ArithmeticAllDegreesFormCondition_28 L L w) (h : IsBoxSum G B L)
include h

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem addIdentity_383 : pairing L G = pairing G G + pairing B G ∧ pairing L B = pairing B G + pairing B B ∧ pairing L L = pairing L G + pairing L B := by
  have hG := h.tendstoGtAtTop_4 G.topConstSmul h.1.symm
  have hB := h.tendstoGtAtTop_4 h.1 B.topConstSmul
  have hL := h.tendstoGtAtTop_4 (h.topBoxCondition G.topConstSmul h.1.symm).symm (h.topBoxCondition h.1 B.topConstSmul).symm
  exact ⟨hG, by rw [hB, matrixIdentityEq_4 G], by rw [hL, matrixIdentityEq_4 G, matrixIdentityEq_4 B]⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem setoidIdentity_24 {c e} (hce : c ≠ e) : G.pointFiltration c = L.pointFiltration c ⊞₂ B.pointFiltration e := by
  rw [h.setoidInProof, IdealIndRenameBindData.equivEqZero (B.setoidInProof_4 hce) (setoidInProof_6 h.1 hce)]

include hw

theorem fieldIdentityEq (e) : conePairing w (submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) = -pairing L B / 2 := by
  have hB : Compatible L B := h.topBoxCondition h.1 B.topConstSmul
  obtain ⟨t, u, het, heuImpl, htu⟩ := encodeIff e
  rw [(hw.fieldIdentity het heuImpl htu).matrixIdentity_67 (setoidInProof_6 hB.symm het), matrixIdentity_161 hB heuImpl.symm]

theorem submonoidEndIdentity_18 (e) : radius (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) ^ 2 = pairing G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := addIdentity_383 h
  rw [powEqMatrix, hw.powEqFinrank, ← matrixEqPow, submonoidEnd.matrixIdentity_67, matrixIdentity_193 B.topConstSmul, fieldIdentityEq hw h]
  linarith

theorem frameInProof_74 {s e c} (constantZeroNumberField : s ≠ e) (hscImpl : s ≠ c) (qIdentity : e ≠ c) :
    Frame (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) (onePointEmbedding p s) (onePointEmbedding p e) (onePointEmbedding p c) (L.pointFiltration s) (L.pointFiltration e) (G.pointFiltration c) := by
  obtain ⟨h₁, h₂, h₃⟩ := addIdentity_383 h
  have hB : Compatible L B := h.topBoxCondition h.1 B.topConstSmul
  have hfin : submonoidEnd.MatrixSubmonoidEndCondition (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) := hw.fin.box (submonoidEndValuationBound _)
  have hdegImpl := submonoidEndBound_6 ((onePointEmbedding p).injective.ne constantZeroNumberField) ((onePointEmbedding p).injective.ne hscImpl) ((onePointEmbedding p).injective.ne qIdentity)
    (L.pointFiltration s) (L.pointFiltration e) (G.pointFiltration c) (B.pointFiltration e) hw.fin
  rw [hw.con, hw.con, hw.dg, matrixIdentity_161 hB constantZeroNumberField, matrixIdentity_193 hB, matrixIdentity_161 h.1 qIdentity.symm, matrixIdentityEq_4 G B] at hdegImpl
  have hcon := submonoidEnd.addBound_8 w (onePointEmbedding p c) (L.pointFiltration c) (B.pointFiltration e)
  rw [← setoidIdentity_24 h qIdentity.symm, hw.con, matrixIdentity, fieldIdentityEq hw h] at hcon
  have htwo := submonoidEndBound_10 ((onePointEmbedding p).injective.ne constantZeroNumberField) (L.setoidInProof_4 constantZeroNumberField) hfin
  have hle := submonoidEndLePow (onePointEmbedding p c) (G.pointFiltration c) (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e))
  rw [setoidEqPow, submonoidEndIdentity_18 hw h] at hle
  refine ⟨(onePointEmbedding p).injective.ne constantZeroNumberField, (onePointEmbedding p).injective.ne hscImpl, (onePointEmbedding p).injective.ne qIdentity, L.setoidInProof_4 constantZeroNumberField, hfin, ?_, ?_⟩
  · linarith
  · rw [setoidEqPow, submonoidEndIdentity_18 hw h]
    linarith

theorem matrixBound_220 (e) : pairing L G / 2 ≤ conePairing w (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) := by
  obtain ⟨-, -, h₃⟩ := addIdentity_383 h
  have h₄ := matrixBound w w (submonoidEnd.coeffEqSupport _ (B.pointFiltration e))
  rw [matrixEqPow, hw.powEqFinrank, fieldIdentityEq hw h] at h₄
  linarith

theorem frameEq (s e) : w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration s) = w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e) := by
  by_cases constantZeroNumberField : s = e
  · rw [constantZeroNumberField]
  obtain ⟨h₁, h₂, h₃⟩ := addIdentity_383 h
  have hB : Compatible L B := h.topBoxCondition h.1 B.topConstSmul
  obtain ⟨c, hscImpl, qIdentity⟩ := sDistinct_4 s e
  have h₄ := (frameInProof_74 hw h constantZeroNumberField hscImpl qIdentity).matrixIdentity_67 (setoidInProof_6 hB.symm constantZeroNumberField)
  rw [matrixIdentity_161 h.1 hscImpl.symm, matrixIdentityEq_4 G B] at h₄
  have h₅ := matrixBound (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) w (submonoidEnd.coeffEqSupport _ (B.pointFiltration s))
  have h₆ := matrixBound_220 hw h e
  rw [matrixIdentity] at h₆
  refine (xEqY ?_).symm
  rw [submonoidEndIdentity_18 hw h, submonoidEndIdentity_18 hw h]
  linarith

theorem finBox (e) : ArithmeticAllDegreesFormCondition_28 L G (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) := by
  have hG : Compatible L G := h.topBoxCondition G.topConstSmul h.1.symm
  have hfin : submonoidEnd.MatrixSubmonoidEndCondition (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) := hw.fin.box (submonoidEndValuationBound _)
  have hfull : ∀ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (G.pointFiltration s) (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) = pairing G G / 2 := fun s => by
    obtain ⟨t, u, hst, hsuImpl, htu⟩ := encodeIff s
    have h₁ := (frameInProof_74 hw h htu hst.symm hsuImpl.symm).full
    have h₂ := submonoidEndLePow (onePointEmbedding p s) (G.pointFiltration s) (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration u))
    rw [setoidEqPow, submonoidEndIdentity_18 hw h, frameEq hw h u e] at h₁ h₂
    linarith
  have hcon : ∀ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (L.pointFiltration s) (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) = pairing L G / 2 := fun s => by
    have h₁ := submonoidEnd.matrixBound_3 (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) (onePointEmbedding p s) (L.pointFiltration s)
    rw [zIdentity_19 (z := G.pointFiltration s) (by rw [setoidEqPow, submonoidEndIdentity_18 hw h, hfull, two_mul]), matrixIdentity_193 hG] at h₁
    have h₂ := submonoidEnd.matrixLeSub w (w ⊞₂ submonoidEnd.coeffEqSupport _ (B.pointFiltration e)) (onePointEmbedding p s) 0 (L.pointFiltration s)
    have h₃ : dist (0 : M.F) (L.pointFiltration s) ^ 2 = pairing L L / 2 := by rw [dist_comm]; exact setoidEqPow L s
    rw [h₃, hw.powEqFinrank, hw.con, submonoidEnd.valueEqZero_29, submonoidEnd.valueEqZero_29] at h₂
    rw [show pairing L L / 2 + pairing L L / 2 - 2 * (pairing L L / 2 - 0) = 0 by ring, Real.sqrt_zero] at h₂
    linarith [matrixBound_220 hw h e]
  refine ⟨hfin, submonoidEndIdentity_18 hw h e, hfull, hcon, le_antisymm ?_ ?_⟩
  · obtain ⟨t, u, het, heuImpl, htu⟩ := encodeIff e
    have h₁ := (frameInProof_74 hw h het.symm htu heuImpl).dg
    rw [hcon, hcon] at h₁
    linarith
  · obtain ⟨t, het, -⟩ := sDistinct_4 e e
    have h₁ := submonoidEndBound_10 ((onePointEmbedding p).injective.ne het) (L.setoidInProof_4 het) hfin
    rw [hcon, hcon] at h₁
    linarith
end

end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
