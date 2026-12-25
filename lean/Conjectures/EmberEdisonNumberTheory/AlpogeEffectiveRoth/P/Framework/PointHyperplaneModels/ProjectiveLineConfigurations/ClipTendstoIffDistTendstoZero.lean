module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.StarPosSpec
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
namespace LeOfTendstoOfTendstoSqueezeZeroTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (Λ : Frobenius K)

def lab (f : ℕ) (x : OneCoordFiltration M) : OneCoordFiltration M := (Λ.Q f)⁻¹ • roundedTruncation (f * Λ.q ^ f) (Λ.Q f • x)

theorem labEqZIdentity (f : ℕ) (x : OneCoordFiltration M) : Λ.Q f • lab Λ f x = roundedTruncation (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [lab, ← mul_smul, mul_inv_cancel₀ (Λ.starPos f).ne', one_smul]

theorem distBound_73 (f : ℕ) (x : OneCoordFiltration M) : dist (lab Λ f x) x ≤ √M.mass / Λ.Q f + dist (x.truncate f) x := by
  have Q := (Λ.starPos f).ne'
  have clip : (Λ.Q f • x).truncate (f * Λ.q ^ f : ℕ) = Λ.Q f • x.truncate f := by
    rw [← L2Filtration.mulIdentity_66 Q, Frobenius.Q, Nat.cast_mul, mul_comm]
  have round := L2Filtration.distLeMul (θ := 0) one_pos (Λ.Q f • x.truncate f)
  refine (dist_triangle _ (x.truncate f) _).trans (add_le_add_left ?_ _)
  rw [le_div_iff₀' (NNReal.coe_pos.2 (Λ.starPos f)), ← RadialMetricAction.distIdentity, labEqZIdentity, roundedTruncation, clip, dist_comm]
  exact round.trans_eq (one_mul _)

theorem tendstoGtLab (hq : 1 < Λ.q) (x : OneCoordFiltration M) : Tendsto (lab Λ · x) atTop (𝓝 x) := by
  have Q : Tendsto (fun f => (Λ.Q f : ℝ)) atTop atTop := by
    simpa only [Frobenius.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] using
      tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast (α := ℝ).2 hq)
  have clip := tendsto_iff_dist_tendsto_zero.1 ((L2Filtration.tendstoGeAtTop x).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (distBound_73 Λ · x) ?_)
  simpa using (Q.const_div_atTop √M.mass).add clip

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M)

def eNNRealIdentity (f : ℕ) : submonoidEnd Λ M := (Λ.Q f)⁻¹ • (frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ f

theorem submonoidEndEq (f : ℕ) (s : OnePoint K) : (eNNRealIdentity Λ N z f).ringHomBound s = frobeniusFiber Λ N z s f := by
  rw [eNNRealIdentity, submonoidEnd.matrixMatrixIdentityEq, SaturatedFiltration.matrixTendstoNhdsUniqueEq, frobeniusFiber]

theorem labGt_2 (f : ℕ) : submonoidEnd.DegMatrixCondition N (fun v => lab Λ f (z v)) (eNNRealIdentity Λ N z f) := by
  classical
  refine BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.starPosSpec f ?_
  have e : Λ.Q f • submonoidEnd.valuationBound_3^[f] (eNNRealIdentity Λ N z f) = (frobeniusData Λ N z f).saturatedFiltration.submonoidEnd_3 Λ 0 := submonoidEnd.submonoidEndStepEq _ _ fun s => by
    rw [submonoidEnd.matrixMatrixIdentityEq, BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.valuationBoundIdentity_25, submonoidEndEq, frobeniusFiber, ← mul_smul, mul_inv_cancel₀ (Λ.starPos f).ne', one_smul,
      Λ.sIdentity_7, SaturatedFiltration.matrixTendstoNhdsUniqueEq, Λ.sIdentity_9]
  rw [e]
  refine Data.eRealSubmonoidEnd _ Λ _ _ (fun v => ((N.image (Λ.down f)).equivFin.symm v).1) (fun v => ⟨fun hvImpl => ?_, ?_⟩)
    (fun v => (matrixIff_5 _ _).2 rfl) fun v => (labEqZIdentity ..).symm
  · exact ⟨(N.image (Λ.down f)).equivFin ⟨v, hvImpl⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _

omit [Infinite K] in
theorem negOneSmulNegNeZeroEq (c : SaturatedFiltration M) (s : OnePoint K) : c.fiber (onePointMatrix (toZeroMatrix s)) = c.fiber (homogeneousCoords s) := by
  rcases onePointAddNegEqZeroEq s with e | e
  · rw [e]
  · refine L2Filtration.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).matrixMatrixIdentityEq _ (neg_ne_zero.2 one_ne_zero)

omit [Infinite K] in
theorem offMemImage {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (frobeniusData Λ N z f).subalgebraMvPolynomial (onePointMatrix (toZeroMatrix (Λ.down f s))) := by
  classical
  have off : (frobeniusData Λ N z f).subalgebraMvPolynomial (homogeneousCoords (Λ.down f s)) := ⟨valueNeZero_4 _, fun v h => hs <| by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 ((N.image (Λ.down f)).equivFin.symm v).2
    exact BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.injectiveInProof_24 f (e.trans ((matrixIff_5 _ _).1 h)) ▸ hw⟩
  rcases onePointAddNegEqZeroEq (Λ.down f s) with e | e <;> rw [e]
  · exact off
  · refine ⟨neg_ne_zero.2 off.1, fun v h => off.2 v ?_⟩
    simp only [Data.natDegreeNeEval, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h

theorem matrixBound_218 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (f : ℕ) (c : SaturatedFiltration M) :
    conePairing (eNNRealIdentity Λ N z f) (c.submonoidEnd_3 Λ f) / ξ ≤ submonoidEnd.isIntegralToSubring s (ξ⁻¹ • frobeniusFiber Λ N z s f) (c.submonoidEnd_3 Λ f) := by
  classical
  have card : (N.image (Λ.down f)).card = N.card := Finset.card_image_of_injective N (BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.injectiveInProof_24 f)
  have addBound_2 := geOfTendstoEventuallyGtAtTopLe (frobeniusData Λ N z f) (by convert card ▸ h2) (by rw [matrixEqOne_2]; exact one_ne_zero)
    (offMemImage Λ N z hs f) ξ (by convert card ▸ hξ) h0 c
  rw [negOneSmulNegNeZeroEq] at addBound_2
  rw [eNNRealIdentity, matrixIdentity_4, SaturatedFiltration.matrixIdentity_123, SaturatedFiltration.constSubmonoidEndEq, frobeniusFiber, smul_comm, ← mul_smul (Λ.Q f),
    mul_inv_cancel₀ (Λ.starPos f).ne', one_smul, mul_div_assoc, NNReal.coe_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right addBound_2 (Λ.Q f).coe_nonneg

theorem tendstoGtAtTop_81 (η : submonoidEnd Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → SaturatedFiltration M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).submonoidEnd_3 Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ isOpenMemTarget _ using fun n : ℕ => η.isAdmissibleEqRange η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (isOpenMemTarget n))
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem matrixBound_86 {h : submonoidEnd Λ M} (hh : Tendsto (eNNRealIdentity Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) {x : OneCoordFiltration M} (hx : Tendsto (frobeniusFiber Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : submonoidEnd Λ M) : conePairing h η / ξ ≤ submonoidEnd.isIntegralToSubring s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := tendstoGtAtTop_81 Λ η
  have lab : Tendsto (fun n => ξ⁻¹ • frobeniusFiber Λ N z s (f n)) atTop (𝓝 (ξ⁻¹ • x)) :=
    Tendsto.comp (g := fun p : ℝ≥0 × OneCoordFiltration M => p.1 • p.2) (RadialMetricAction.continuousGe.tendsto (ξ⁻¹, x))
      (tendsto_const_nhds.prodMk_nhds (hx.comp hf))
  exact le_of_tendsto_of_tendsto' ((BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLim (hh.comp hf) hc).div_const _) (BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtMatrix_2 s lab hc)
    fun n => matrixBound_218 Λ N z h2 hs hξ h0 (f n) (c n)

end LeOfTendstoOfTendstoSqueezeZeroTheory
end ArithmeticProofFramework.ResidueGeometry
