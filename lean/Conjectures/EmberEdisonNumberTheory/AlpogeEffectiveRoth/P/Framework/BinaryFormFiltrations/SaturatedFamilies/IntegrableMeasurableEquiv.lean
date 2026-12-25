module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoGtMatrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IoiDegBound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L] {χ ψ : L → ℝ} {x y : L2Filtration L}

def stepInProof_9 (χ : L → ℝ) (x : L2Filtration L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem stepIdentity_30 (int : Integrable (stepInProof_9 χ x)) : integratedDegree χ x = ∫ a, stepInProof_9 χ x a :=
  degIdentity_2 int

theorem ioiDegEqZero (h₀ : χ ⊥ = 0) : integratedDegree χ (0 : L2Filtration L) = 0 := by rw [← botEqZero, stepIocEq h₀, h₀]

theorem mulIdentity_135 (c : ℝ) (χ : L → ℝ) (x : L2Filtration L) : integratedDegree (fun S => c * χ S) x = c * integratedDegree χ x := by
  simp only [integratedDegree, ← mul_sub, integral_const_mul, mul_add]

private theorem integralIdentity_30 {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (intermediateFieldAlgebraicNumbers : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  classical
  rw [← integral_indicator hs, ← integral_indicator hs, ← smul_eq_mul, ← abs_of_pos ht,
    ← Measure.integral_comp_div, abs_of_pos ht]
  exact integral_congr_ae (.of_forall fun a => by simp only [indicator_apply, intermediateFieldAlgebraicNumbers])

theorem mulIdentity_265 (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : L2Filtration L) : integratedDegree χ (t • x) = t * integratedDegree χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.valueEqZero_3, ioiDegEqZero h₀, NNReal.coe_zero, zero_mul]
  have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  simp only [integratedDegree, stepBoundInProof ht, mul_add]
  rw [integralIdentity_30 measurableSet_Ioi pos (fun a => by simp [div_pos_iff_of_pos_right pos])
      fun a => χ (x.step a),
    integralIdentity_30 measurableSet_Iic pos (fun a => by simp [div_le_iff₀ pos]) fun a => χ (x.step a) - χ ⊤]

theorem stepIdentity_48 {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : L2Filtration L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [stepEqBot, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := by simpa
  have := lintegral_map_equiv (μ := volume) (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
  rw [MeasurableEquiv.coe_mulRight₀, Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv,
    abs_of_nonneg t.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul] at this
  simp only [stepBoundInProof ht, div_eq_mul_inv, this]

theorem subLeDist_25 {C : ℝ} (hC : 0 ≤ C) (evalBoundInProof : ∀ S T, χ S - χ T ≤ C * rankDistance S T)
    (hx : Integrable (stepInProof_9 χ x)) (hy : Integrable (stepInProof_9 χ y)) :
    integratedDegree χ x - integratedDegree χ y ≤ C * √(totalRank L) * dist x y := by
  rw [stepIdentity_30 hx, stepIdentity_30 hy, ← integral_sub hx hy, mul_assoc]
  refine (integral_mono (hx.sub hy) ((integrableLeDist x y).1.const_mul C) fun a => ?_).trans ?_
  · simpa only [Pi.sub_apply, stepInProof_9, sub_sub_sub_cancel_right] using evalBoundInProof _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integrableLeDist x y).2 hC

theorem _root_.ArithmeticProofFramework.RealValuedLattice.subLeMul_3 {C : ℝ} (botValBotGt : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T))
    (S T : L) : χ S - χ T ≤ C * rankDistance S T := by
  have h₁ := (abs_le.1 (botValBotGt S (S ⊓ T) inf_le_left)).2
  have h₂ := (abs_le.1 (botValBotGt T (S ⊓ T) inf_le_right)).1
  rw [addIdentity_27]
  linarith

theorem integrableStep {lo hi : ℝ → ℝ} (measurableGtENNReal : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (stepInProof_9 χ x) :=
  integrable_of_le_of_le (measurableGtENNReal.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => sub_le_sub_right (le a).1 _)
    (.of_forall fun a => sub_le_sub_right (le a).2 _) hlo hhi

theorem iccMembership_6 (A : ℝ≥0) (x : L2Filtration L) : x.truncate A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [stepIdentity, stepIdentity_11, stepEqBot]
    split_ifs <;> first | exact le_top | exact inf_le_left | exact inf_le_right | linarith [A.coe_nonneg]
  · rw [stepIdentity, stepIdentity_23, stepEqBot]
    split_ifs <;> first | exact bot_le | exact le_sup_left | exact le_sup_right | linarith [A.coe_nonneg]

end L2Filtration
end ArithmeticProofFramework
