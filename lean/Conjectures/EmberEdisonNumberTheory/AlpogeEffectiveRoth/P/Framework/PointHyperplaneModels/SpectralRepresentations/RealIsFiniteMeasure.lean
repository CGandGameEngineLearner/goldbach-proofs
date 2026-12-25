module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.StepBoundOnePoint
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.MeasureExtOfIciEq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsFiniteMeasureLogbTheory
open BoundedWeight

section AnalyticAtFderivCondition_5
variable {q : ℝ} {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
theorem realEqAdd (hν : Integrable (fun a => a) ν) (hν' : Integrable (fun a => a) ν') {α β γ : ℝ}
    (e : ∀ l ∈ Icc 1 q, ∫ a, max (a - l) 0 ∂ν - ∫ a, max (a - l) 0 ∂ν' = α * l ^ 2 + β * l + γ) {b : ℝ}
    (hb : b ∈ Ioc 1 q) : ν.real (Ici b) - ν'.real (Ici b) = -(2 * α * b + β) := by
  have lim : Tendsto (fun ξ : ℝ => α * ξ⁻¹ - (2 * α * b + β)) atTop (𝓝 (α * 0 - (2 * α * b + β))) :=
    (tendsto_inv_atTop_zero.const_mul α).sub_const _
  rw [mul_zero, zero_sub] at lim
  refine tendsto_nhds_unique ((IntegrableConstIsFiniteMeasureTheory.tendstoGtMax hν b).sub (IntegrableConstIsFiniteMeasureTheory.tendstoGtMax hν' b)) (lim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually (gt_mem_nhds (sub_pos.2 hb.1))] with ξ hξ h
  have h₁ := e b ⟨hb.1.le, hb.2⟩
  have h₂ := e (b - ξ⁻¹) ⟨by linarith, by linarith [hb.2, inv_pos.2 hξ]⟩
  have h₃ : ξ * ξ⁻¹ = 1 := mul_inv_cancel₀ hξ.ne'
  linear_combination ξ * h₁ - ξ * h₂ - (α * ξ⁻¹ - (2 * α * b + β)) * h₃
omit [IsFiniteMeasure ν] in
theorem realIdentity_10 (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : b ≤ 1) : ν.real (Ici b) = ν.real univ := by
  have hs : Ico (1 : ℝ) q ⊆ Ici b :=
    fun x (hx : 1 ≤ x ∧ x < q) => show b ≤ x from hb.trans hx.1
  exact measureReal_congr (ae_eq_univ.2
    (measure_mono_null (compl_subset_compl.2 hs) h))
omit [IsFiniteMeasure ν] in
theorem realEqZero (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : q ≤ b) : ν.real (Ici b) = 0 := by
  have sub : Ici b ⊆ (Ico 1 q)ᶜ := fun a ha ha' => (hb.trans ha).not_gt ha'.2
  rw [measureReal_def, measure_mono_null sub h, ENNReal.toReal_zero]
theorem volumeIdentity_9 (hq : 1 ≤ q) (h : ν (Ico 1 q)ᶜ = 0) (h' : ν' (Ico 1 q)ᶜ = 0) (c : ℝ≥0)
    (e : ∀ b ∈ Icc 1 q, ν.real (Ici b) = ν'.real (Ici b) + c * (q - b)) :
    ν = ν' + c • volume.restrict (Ico 1 q) := by
  refine Measure.ext_of_Ici _ _ fun b => (measureReal_eq_measureReal_iff).1 ?_
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_restrict_apply measurableSet_Ici, inter_comm,
    Ico_inter_Ici, Real.volume_real_Ico]
  rcases le_total b 1 with hb | hb
  · rw [realIdentity_10 h hb, realIdentity_10 h' hb, ← realIdentity_10 h le_rfl, ← realIdentity_10 h' le_rfl,
      e 1 ⟨le_rfl, hq⟩, max_eq_left hb, max_eq_left (sub_nonneg.2 hq)]
  rw [max_eq_right hb]
  rcases le_total b q with hb' | hb'
  · rw [e b ⟨hb, hb'⟩, max_eq_left (sub_nonneg.2 hb')]
  · rw [realEqZero h hb', realEqZero h' hb', max_eq_right (sub_nonpos.2 hb'), mul_zero, add_zero]
end AnalyticAtFderivCondition_5

def wt (m : Measure ℝ) : Measure ℝ := m.withDensity fun a => ENNReal.ofReal a

variable {p : ℕ} {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
  (h : m (Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Ico 1 (p : ℝ))ᶜ = 0)
include h
omit [IsFiniteMeasure m] in
theorem icoEqZero_2 : wt m (Ico 1 (p : ℝ))ᶜ = 0 := withDensity_absolutelyContinuous _ _ h
theorem integrableGt_12 : Integrable (fun a => a) m :=
  integrableInProof_3 h measurable_id p fun _ ha => (abs_of_pos (one_pos.trans_le ha.1)).trans_le ha.2.le
theorem isFiniteMeasureInProof_3 : IsFiniteMeasure (wt m) := isFiniteMeasure_withDensity_ofReal (integrableGt_12 h).2
omit [IsFiniteMeasure m] in
theorem integralIdentity_25 (f : ℝ → ℝ) : ∫ a, f a ∂wt m = ∫ a, a * f a ∂m := by
  rw [wt, integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha => ?_)
  simp only [ENNReal.toReal_ofReal (zero_le_one.trans ha.1), smul_eq_mul]
omit [IsFiniteMeasure m] in
theorem integralEqReal : ∫ a, a⁻¹ ∂wt m = m.real univ := by
  rw [integralIdentity_25 h, ← mul_one (m.real univ), ← smul_eq_mul, ← integral_const]
  exact integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha =>
    mul_inv_cancel₀ (one_pos.trans_le ha.1).ne')
omit [IsFiniteMeasure m] in
theorem withDensityEqM : (wt m).withDensity (fun a => (ENNReal.ofReal a)⁻¹) = m :=
  withDensity_inv_same ENNReal.measurable_ofReal
    ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun _ ha => (ENNReal.ofReal_pos.2 (one_pos.trans_le ha.1)).ne')
    (.of_forall fun _ => ENNReal.ofReal_ne_top)
theorem integrableGt_10 : Integrable (fun a => a⁻¹) m :=
  integrableInProof_3 h measurable_inv 1 fun _ ha =>
    (abs_of_pos (inv_pos.2 (one_pos.trans_le ha.1))).trans_le (inv_le_one_of_one_le₀ ha.1)

variable [Fact p.Prime]
omit h in
theorem powEqMax {l μ : ℝ} (hl : l ∈ Icc (1 : ℝ) p) (hμ : μ ∈ Ico (1 : ℝ) p) :
    stepBoundOnePoint p l μ ^ 2 = ((p + 1) * l / 2 - p * μ) ^ 2 - (p + 1) * (p - 1) * (μ * max (μ - l) 0) := by
  have hp : (1 : ℝ) < p := pStrictBound
  have hl₀ : 0 < l := one_pos.trans_le hl.1
  rw [powEqLogbPrime]
  rcases le_or_gt l μ with hle | hlt
  · rw [logbPrimeIdentity hl₀ hle (by nlinarith [hμ.2, hl.1]), max_eq_left (sub_nonneg.2 hle)]
    ring
  · rw [← logbPrimeIdentity_2 (one_pos.trans_le hμ.1) hl₀.le,
      logbPrimeIdentity hl₀ (by nlinarith [hμ.1, hl.2]) (by nlinarith), max_eq_right (sub_nonpos.2 hlt.le)]
    ring
theorem constInProof_14 {l : ℝ≥0} (hl : (l : ℝ) ∈ Icc (1 : ℝ) p) : (const (p := p) l).measureLogbPrime m =
    (p + 1) ^ 2 / 2 * m.real univ * l ^ 2 - 2 * (p + 1) * p * (wt m).real univ * l + 2 * p ^ 2 * ∫ a, a ∂wt m -
      2 * (p + 1) * (p - 1) * ∫ a, max (a - l) 0 ∂wt m := by
  have := isFiniteMeasureInProof_3 h
  have i₁ := integrableGt_10 (icoEqZero_2 h)
  have i₂ := integrableGt_12 (icoEqZero_2 h)
  have i₃ : Integrable (fun a : ℝ => max (a - l) 0) (wt m) :=
    (i₂.sub (integrable_const _)).sup (integrable_const 0)
  have e : ∫ a, ((p + 1) ^ 2 / 2 * l ^ 2 * a⁻¹ - 2 * (p + 1) * p * l + 2 * p ^ 2 * a -
      2 * (p + 1) * (p - 1) * max (a - l) 0 : ℝ) ∂wt m = (const (p := p) l).measureLogbPrime m := by
    rw [integralIdentity_25 h, primeMeasurable]
    refine integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha => ?_)
    have ha₀ : a ≠ 0 := (one_pos.trans_le ha.1).ne'
    change _ = 2 * stepBoundOnePoint p l a ^ 2
    rw [powEqMax hl ha]
    field_simp
    ring
  rw [← e, integral_sub, integral_add, integral_sub, integral_const, integral_const_mul, integral_const_mul,
    integral_const_mul, integralEqReal h, smul_eq_mul]
  · ring
  exacts [i₁.const_mul _, integrable_const _, (i₁.const_mul _).sub (integrable_const _), i₂.const_mul _,
    ((i₁.const_mul _).sub (integrable_const _)).add (i₂.const_mul _), i₃.const_mul _]

include h'
variable (e : ∀ l : ℝ≥0, 0 < l → (const (p := p) l).measureLogbPrime m = (const (p := p) l).measureLogbPrime m')
include e
theorem realIdentity_9 {b : ℝ} (hb : b ∈ Icc (1 : ℝ) p) : (wt m).real (Ici b) =
    (wt m').real (Ici b) + (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) * (p - b) := by
  have := isFiniteMeasureInProof_3 h
  have := isFiniteMeasureInProof_3 h'
  have hp : (0 : ℝ) < p - 1 := sub_pos.2 pStrictBound
  have key := fun b hb => realEqAdd (q := p) (b := b) (integrableGt_12 (icoEqZero_2 h)) (integrableGt_12 (icoEqZero_2 h'))
    (α := (p + 1) * (m.real univ - m'.real univ) / (4 * (p - 1)))
    (β := -(p * ((wt m).real univ - (wt m').real univ) / (p - 1)))
    (γ := p ^ 2 * (∫ a, a ∂wt m - ∫ a, a ∂wt m') / ((p + 1) * (p - 1))) (fun l hl => by
      lift l to ℝ≥0 using zero_le_one.trans hl.1
      have h₁ := e l (NNReal.coe_pos.1 (one_pos.trans_le hl.1))
      rw [constInProof_14 h hl, constInProof_14 h' hl] at h₁
      field_simp
      linear_combination -2 * h₁) hb
  have h₁ := key p ⟨pStrictBound, le_rfl⟩
  rw [realEqZero (icoEqZero_2 h) le_rfl, realEqZero (icoEqZero_2 h') le_rfl] at h₁
  have h₂ : (wt m).real univ - (wt m').real univ = (p + 1) * (m.real univ - m'.real univ) / 2 := by
    have hp₀ : (p : ℝ) ≠ 0 := by linarith
    field_simp at h₁
    exact mul_left_cancel₀ hp₀ (by linear_combination -h₁ / 4)
  rcases hb.1.eq_or_lt with rfl | hb₁
  · rw [realIdentity_10 (icoEqZero_2 h) le_rfl, realIdentity_10 (icoEqZero_2 h') le_rfl, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hp.ne', ← h₂, add_sub_cancel]
  · have h₃ := key b ⟨hb₁, hb.2⟩
    rw [h₂] at h₃
    rw [← sub_eq_iff_eq_add', h₃]
    field_simp
    ring
theorem mIdentity_31 (hle : m'.real univ ≤ m.real univ) : m = m' := by
  have := isFiniteMeasureInProof_3 h
  have := isFiniteMeasureInProof_3 h'
  have hp : (0 : ℝ) < p - 1 := sub_pos.2 pStrictBound
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) :=
    ⟨⟨_, div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hle)) (by positivity)⟩, rfl⟩
  have hν := volumeIdentity_9 (pStrictBound (p := p)).le (icoEqZero_2 h) (icoEqZero_2 h') c fun b hb => hc ▸ realIdentity_9 h h' e hb
  have hL : volume.restrict (Ico (1 : ℝ) p) (Ico 1 (p : ℝ))ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty]
  have differentiableOnEqExp : ∫ a in Ico (1 : ℝ) p, a⁻¹ = Real.log p := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le pStrictBound.le, integral_inv, div_one]
    rw [uIcc_of_le pStrictBound.le]
    exact fun h₀ => zero_lt_one.not_ge h₀.1
  have hΔ : m.real univ = m'.real univ + c * Real.log p := by
    rw [← integralEqReal h, hν,
      integral_add_measure (integrableGt_10 (icoEqZero_2 h')) (integrableGt_10 hL).smul_measure_nnreal, integralEqReal h',
      integral_smul_nnreal_measure, differentiableOnEqExp, NNReal.smul_def, smul_eq_mul]
  have hlt := Real.lt_log_one_add_of_pos hp
  rw [add_sub_cancel, div_lt_iff₀ (by linarith)] at hlt
  have hc₀ : c = 0 := by
    by_contra hNeInProof
    have hpos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hNeInProof)
    rw [eq_div_iff (by positivity), hΔ] at hc
    nlinarith [mul_lt_mul_of_pos_left hlt hpos]
  rw [hc₀, zero_smul, add_zero] at hν
  rw [← withDensityEqM h, hν, withDensityEqM h']

theorem constCountableGe : m = m' :=
  (le_total (m'.real univ) (m.real univ)).elim (mIdentity_31 h h' e)
    fun hle => (mIdentity_31 h' h (fun l hl => (e l hl).symm) hle).symm

end ArithmeticProofFramework.ResidueGeometry.IsFiniteMeasureLogbTheory
