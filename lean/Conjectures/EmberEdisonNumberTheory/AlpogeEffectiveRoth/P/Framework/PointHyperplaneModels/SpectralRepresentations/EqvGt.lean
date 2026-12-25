module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.Spec

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory.Spec
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel AeTendstoAverageClosedBallEqIccTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : PointHyperplaneModel a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem castDiv : lo ≤ p * lo := le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)
theorem measurableInvSuppGt : IntegralIdentityLogCondition S.n fun x => x⁻¹ :=
  .memLpOfBound measurable_inv lo⁻¹ (S.supp.mono fun _ hx =>
    ⟨inv_nonneg.2 (hlo.le.trans hx.1), inv_anti₀ hlo hx.1⟩)

theorem submonoidLeIntegral {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : IntegralIdentityLogCondition S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    submonoidInProof_7 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (pairing X (S.J.I ψ) - pairing (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2 ≤
      (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ht0Impl : 0 < t := hlo.trans_le ht.1
  have hz := S.measurableInvSuppGt hlo
  let c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp only [c, NNReal.coe_inv, Real.coe_toNNReal _ (mul_pos hp ht0Impl).le]
  have hr := (polynomialIdentity_35 (n := S.n) (p := p) t).smul c
  have hDistLeE : (fun x => c * polynomialIdentity_2 p t x) ≤ᵐ[S.n] fun x => x⁻¹ := S.supp.mono fun x hx => by
    have hx0 := hlo.trans_le hx.1
    simp only [polynomialIdentity_2, hc]
    split_ifs with h
    · rw [mul_inv_rev, inv_mul_cancel_right₀ hp.ne']
      exact inv_anti₀ hx0 h
    · rw [mul_one]
      exact inv_anti₀ hx0 (hx.2.trans (mul_le_mul_of_nonneg_left ht.1 hp.le))
  have hle := (S.upper t ht.1).smul c
  rw [PointHyperplaneModel.mulIdentity_29, inv_mul_cancel₀ (Real.toNNReal_pos.2 (mul_pos hp ht0Impl)).ne', PointHyperplaneModel.xIdentity_5] at hle
  obtain ⟨D, hD⟩ := hle.congr (eqvInProof (S.J.eqvSmul c (polynomialIdentity_35 t) hr (.of_forall fun _ => rfl))) (eqvInProof_2 X)
  have hC := S.J.boxCondition_4 hr (hz.intermediateFieldGt hr hDistLeE) hz (.of_forall fun x => by ring)
  have h := addBound_148 hD hC (S.base hz).symm (S.J.compat hr hψ) (S.base hψ).symm (S.J.compat hz hψ)
  rw [S.J.matrixInProof (hz.intermediateFieldGt hr hDistLeE) hψ] at h
  refine (sub_le_iff_le_add'.2 h).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((hz.intermediateFieldGt hr hDistLeE).integrableGtGaussianReal hψ) (hψ.integrableInProof.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [polynomialIdentity_2, ite_eq_left h₅, hc, mul_inv_rev, inv_mul_cancel_right₀ hp.ne', inv_sub_inv hx0.ne' ht0Impl.ne',
    inv_mul_eq_div]
  refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
  rw [sq]
  exact mul_le_mul h₂.1 ht.1 hlo.le hx0.le

theorem detEqOne_2 : Le (S.J.I fun x => x⁻¹) X := by
  have hz := S.measurableInvSuppGt hlo
  refine setoidConditionEqOrNe (S.base hz) (sub_nonpos.1 (valueNonpos_8 (castDiv hlo) one_pos S.supp
    (fun ψ => submonoidInProof_7 X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (pairing X (S.J.I ψ) - pairing (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => ?_) (fun δ _ t ht ψ hψ hs => S.submonoidLeIntegral hlo ht hψ hs) hz))
  have hs := S.J.boxCondition_4 hφ hψ hχ (.of_forall h)
  have h₁ := submonoidBound_3 hs X (S.J.I fun x => x⁻¹)
  have h₂ := addIdentity_161 hs (S.base hφ) (S.base hψ)
  have h₃ := addIdentity_161 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
  linarith

omit hlo in
theorem mulLePolynomialIdentity {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : Compatible X W) (h : Compatible (S.J.I (polynomialIdentity_2 p s)) W) :
    s * pairing X W ≤ pairing (S.J.I (polynomialIdentity_2 p s)) W := by
  have := (S.lower s hs).leAddOfNonnegRightValueNonnegLe (xIdentitySmul hX _) h
  rwa [mulIdentity_49, Real.coe_toNNReal _ h0] at this

theorem subLeIntegral_2 {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : IntegralIdentityLogCondition S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    pairing X (S.J.I ψ) - pairing (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hz := S.measurableInvSuppGt hlo
  have hs0 : lo / 2 < t - δ := by linarith [hδ.2, ht.1]
  have hs1 : 0 < t - δ := by linarith
  have h₁ := S.mulLePolynomialIdentity hs1.le (by linarith [hδ.1, ht.2]) (S.base hψ).symm (S.J.compat (polynomialIdentity_35 _) hψ)
  rw [← le_inv_mul_iff₀ hs1, S.J.matrixInProof (polynomialIdentity_35 _) hψ, ← integral_const_mul] at h₁
  have i₁ := ((polynomialIdentity_35 (n := S.n) (p := p) (t - δ)).integrableGtGaussianReal hψ).const_mul (t - δ)⁻¹
  refine (sub_le_sub_right h₁ _).trans ?_
  rw [S.J.matrixInProof hz hψ, ← integral_sub i₁ (hz.integrableGtGaussianReal hψ), ← integral_const_mul]
  refine integral_mono_ae (i₁.sub (hz.integrableGtGaussianReal hψ)) (hψ.integrableInProof.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [polynomialIdentity_2, ite_eq_right h₄.not_ge, one_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  rw [inv_sub_inv hs1.ne' hx0.ne', inv_mul_eq_div]
  exact div_le_div₀ hδ.1.le (by linarith) (by positivity) (mul_le_mul hs0.le h₂.1 hlo.le hs1.le)

theorem eqvGt : Eqv (S.J.I fun x => x⁻¹) X := by
  have hz := S.measurableInvSuppGt hlo
  have a₁ : IntegralIdentityLogCondition S.n fun _ => 1 := .const zero_le_one
  have h₁ := valueNonpos_8 (castDiv hlo) (half_pos hlo) S.supp
    (fun ψ => pairing X (S.J.I ψ) - pairing (S.J.I fun x => x⁻¹) (S.J.I ψ)) (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.boxCondition_4 hφ hψ hχ (.of_forall h)
      have h₂ := addIdentity_161 hs (S.base hφ) (S.base hψ)
      have h₃ := addIdentity_161 hs (S.J.compat hφ hz) (S.J.compat hψ hz)
      linarith) (fun δ hδ t ht ψ hψ hs => S.subLeIntegral_2 hlo hδ ht hψ hs) a₁
  obtain ⟨O, hO⟩ := S.detEqOne_2 hlo
  have hAlgebraMapIffValuation_2 : ∀ {ψ}, IntegralIdentityLogCondition S.n ψ → Compatible O (S.J.I ψ) := fun hψ => hO.topBoxCondition_2 (S.J.compat hz hψ) (S.base hψ).symm
  have h₂ := hO.tendstoGtAtTop_4 (S.J.compat hz a₁) (hAlgebraMapIffValuation_2 a₁)
  have h₃ := S.mulLePolynomialIdentity (half_pos hlo).le ((half_le_self hlo.le).trans (castDiv hlo)) (eqvInProof_22 hO)
    (hAlgebraMapIffValuation_2 (polynomialIdentity_35 _)).symm
  have h₄ : Eqv (S.J.I (polynomialIdentity_2 p (lo / 2))) (S.J.I fun _ => 1) := S.J.comapAlgebraMap_2 a₁ (polynomialIdentity_35 _) (S.supp.mono fun x hx => by
    rw [polynomialIdentity_2, ite_eq_right ((half_lt_self hlo).trans_le hx.1).not_ge])
  rw [eqvEqvEq h₄ (eqvInProof_2 O), matrixIdentityEq_4 (S.J.I _) O] at h₃
  have h₅ : pairing X O ≤ 0 := by
    by_contra h
    linarith [mul_pos (half_pos hlo) (not_le.1 h)]
  have h₆ := hO.tendstoGtAtTop_4 hO.1 (topConstSmul O)
  have h₇ := eqvGe (hAlgebraMapIffValuation_2 hz) (by linarith [hO.1.valueNonneg_57])
  exact eqvInProof_23 (boxConditionGe (topConstSmul _)) (boxCondition_2 hO (eqvInProof_2 _) h₇ (eqvInProof_2 _))

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory.Spec
