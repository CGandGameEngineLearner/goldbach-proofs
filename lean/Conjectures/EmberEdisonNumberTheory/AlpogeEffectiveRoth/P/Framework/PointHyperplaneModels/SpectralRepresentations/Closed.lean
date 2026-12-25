module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.StepBoundOnePoint

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsFiniteMeasureLogbTheory
open BoundedWeight

section ArithmeticOrderCarrier
variable {T a : ℝ} [Fact (0 < T)]
theorem integralStrictBound (L : Set C(AddCircle T, ℝ)) (hL : closure L = ⊤) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Ico a (a + T))ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ Ico a (a + T), |f μ| ≤ C)
    {ε : ℝ} (hε : 0 < ε) : ∃ θ ∈ L, ∫ μ, (f μ - θ μ) ^ 2 ∂m < ε := by
  set F : AddCircle T → ℝ := AddCircle.liftIco T a f
  have hF : Measurable F := (hf.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIco T a).measurable
  set n : Measure (AddCircle T) := m.map (↑)
  have hF₂ : MemLp F 2 n := .of_bound hF.aestronglyMeasurable C (.of_forall fun z => hC _ (AddCircle.equivIco T a z).2)
  have dense := (ContinuousMap.toLp_denseRange ℝ n (p := 2) ℝ ENNReal.ofNat_ne_top).dense_image
    (ContinuousMap.toLp 2 n ℝ).continuous (dense_iff_closure_eq.2 hL)
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hd⟩ := dense.exists_dist_lt (hF₂.toLp F) (Real.sqrt_pos.2 hε)
  refine ⟨θ, hθ, ?_⟩
  have e₁ : ∫ μ, (f μ - θ μ) ^ 2 ∂m = ∫ z, (F z - θ z) ^ 2 ∂n := by
    rw [integral_map (f := fun z => (F z - θ z) ^ 2) AddCircle.measurable_mk'.aemeasurable
      ((hF.sub θ.continuous.measurable).pow_const 2).aestronglyMeasurable]
    refine integral_congr_ae ((show ∀ᵐ μ ∂m, μ ∈ Ico a (a + T) from h).mono fun μ hμ => ?_)
    simp only [F, AddCircle.liftIco_coe_apply hμ]
  have e₂ : ∫ z, (F z - θ z) ^ 2 ∂n = dist (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ), hF₂.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) n θ] with z h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [e₁, e₂]
  exact (Real.lt_sqrt dist_nonneg).1 hd
end ArithmeticOrderCarrier

variable {p : ℕ} (R : BoundedWeight (p := p) → BoundedWeight (p := p) → Prop)
def InlCondition (θ : ℝ → ℝ) : Prop := ∃ γ γ', R γ γ' ∧ ∀ μ ∈ Ico (1 : ℝ) p, θ μ = γ.1 μ - γ'.1 μ
structure ClosedImpl [Fact p.Prime] : Prop where
  add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ')
  smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)
  neg : ∀ γ γ', R γ γ' → R γ' γ
  pos : ∀ γ γ', R γ γ' → R (γ.logbPrime γ') (.const 0)
  one : R (.const 1) (.const 0)
  star : ∀ l, 0 < l → R ((const l).logbPrimeSmul.add (const l).smulLogbPrime) (.const 0)
variable {R} [Fact p.Prime] (H : ClosedImpl R) {θ θ' : ℝ → ℝ}
omit [Fact p.Prime] in
theorem InlCondition.congr (h : InlCondition R θ) (e : ∀ μ ∈ Ico (1 : ℝ) p, θ' μ = θ μ) : InlCondition R θ' :=
  let ⟨γ, γ', hR, h⟩ := h
  ⟨γ, γ', hR, fun μ hμ => (e μ hμ).trans (h μ hμ)⟩
namespace ClosedImpl
include H
theorem repIdentity_2 (h : InlCondition R θ) (h' : InlCondition R θ') : InlCondition R fun μ => θ μ + θ' μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  obtain ⟨δ, δ', hR', h'⟩ := h'
  refine ⟨_, _, H.add _ _ _ _ hR hR', fun μ hμ => ?_⟩
  change θ μ + θ' μ = (γ.1 μ + δ.1 μ : ℝ) - (γ'.1 μ + δ'.1 μ : ℝ)
  rw [h μ hμ, h' μ hμ]
  ring
theorem repGt (h : InlCondition R θ) : InlCondition R fun μ => -θ μ :=
  let ⟨_, _, hR, h⟩ := h
  ⟨_, _, H.neg _ _ hR, fun μ hμ => (congrArg Neg.neg (h μ hμ)).trans (neg_sub _ _)⟩
theorem inlConditionGtMul (c : ℝ≥0) (h : InlCondition R θ) : InlCondition R fun μ => c * θ μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.smul c _ _ hR, fun μ hμ => ?_⟩
  change c * θ μ = (c * γ.1 μ : ℝ) - (c * γ'.1 μ : ℝ)
  rw [h μ hμ, mul_sub]
theorem repIdentity (c : ℝ) (h : InlCondition R θ) : InlCondition R fun μ => c * θ μ := by
  rcases le_total 0 c with hc | hc
  · exact H.inlConditionGtMul ⟨c, hc⟩ h
  · exact (H.inlConditionGtMul ⟨-c, neg_nonneg.2 hc⟩ (H.repGt h)).congr fun μ _ => (neg_mul_neg c (θ μ)).symm
theorem inlConditionGtMax_2 (h : InlCondition R θ) : InlCondition R fun μ => max (θ μ) 0 := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.pos _ _ hR, fun μ hμ => ?_⟩
  change max (θ μ) 0 = ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) - 0
  rw [h μ hμ, sub_zero, NNReal.coe_sub_def]
theorem inlConditionGtMax (h : InlCondition R θ) (h' : InlCondition R θ') : InlCondition R fun μ => max (θ μ) (θ' μ) :=
  (H.repIdentity_2 (H.inlConditionGtMax_2 (H.repIdentity_2 h (H.repGt h'))) h').congr fun μ _ => by
    rw [← max_add_add_right, neg_add_cancel_right, zero_add]
theorem inlConditionGtMin (h : InlCondition R θ) (h' : InlCondition R θ') : InlCondition R fun μ => min (θ μ) (θ' μ) :=
  (H.repGt (H.inlConditionGtMax (H.repGt h) (H.repGt h'))).congr fun μ _ => by rw [max_neg_neg, neg_neg]
theorem repEqC (c : ℝ) : InlCondition R fun _ => c :=
  (H.repIdentity c (θ := fun _ => 1) ⟨_, _, H.one, fun _ _ => (sub_zero _).symm⟩).congr fun _ _ => (mul_one c).symm
theorem inlCondition_17 {l : ℝ} (hl : 0 < l) : InlCondition R (stepBoundOnePoint p l) := by
  lift l to ℝ≥0 using hl.le
  refine ⟨_, _, H.star l hl, fun μ hμ => ?_⟩
  have hc : 0 ≤ logbPrime_2 p l μ := hl.le.trans (tLeLogbPrime hl (one_pos.trans_le hμ.1)).1
  change stepBoundOnePoint p l μ = (((logbPrime_2 p l μ).toNNReal - (p + 1) / 2 * l : ℝ≥0) : ℝ) +
    (((p + 1) / 2 * l - (logbPrime_2 p l μ).toNNReal : ℝ≥0) : ℝ) - 0
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def, Real.coe_toNNReal _ hc, sub_zero, stepBoundOnePoint]
  push_cast
  rw [mul_div_right_comm, ← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, add_comm]
end ClosedImpl

instance instFact : Fact (0 < (p : ℝ) - 1) := ⟨sub_pos.2 pStrictBound⟩
def addCircle {l : ℝ} (hl : 0 ≤ l) : C(AddCircle ((p : ℝ) - 1), ℝ) :=
  ⟨AddCircle.liftIco ((p : ℝ) - 1) 1 (stepBoundOnePoint p l), AddCircle.liftIco_continuous
    (by rw [add_sub_cancel, stepBoundOnePoint, stepBoundOnePoint, ← logbPrimeIdentity_2 one_pos hl, mul_one])
    ((continuousOnIoi hl).mono fun _ hμ => one_pos.trans_le hμ.1)⟩
theorem addCircle_3 {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ∈ Ico (1 : ℝ) p) : addCircle (p := p) hl μ = stepBoundOnePoint p l μ :=
  AddCircle.liftIco_coe_apply (a := (1 : ℝ)) (p := (p : ℝ) - 1) (f := stepBoundOnePoint p l) (by rwa [add_sub_cancel])
theorem addIff_32 {μ ν : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) (hν : ν ∈ Ico (1 : ℝ) p) :
    stepBoundOnePoint p (2 * μ / (p + 1)) ν = 0 ↔ ν = μ := by
  have hp : (1 : ℝ) < p := pStrictBound
  have hμ₀ : 0 < μ := one_pos.trans_le hμ.1
  have hl : 0 < 2 * μ / (p + 1) := by positivity
  rw [stepBoundOnePoint, abs_eq_zero, sub_eq_zero, show (p + 1) * (2 * μ / (p + 1)) / 2 = μ by field_simp]
  constructor
  · intro e
    rw [logbPrimeEqLogb hl] at e
    have h₀ := RpowLtRpowOfExponentLtRpowLogbTheory.isomorphicImpl hp (one_pos.trans_le hν.1) (t := 1) (m := ⌈Real.logb p (2 * μ / (p + 1) / ν)⌉)
      (n := 0) (by rw [← e, mul_one]; exact hμ) ⟨by simpa using hν.1, by simpa using hν.2⟩
    rw [e, h₀, zpow_zero, mul_one]
  · rintro rfl
    refine (logbPrimeIdentity hl ?_ ?_).symm
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]; nlinarith

theorem ClosedImpl.closureEqTop (H : ClosedImpl R) :
    closure {θ : C(AddCircle ((p : ℝ) - 1), ℝ) | InlCondition R fun μ => θ μ} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨.const _ 0, H.repEqC 0⟩ (fun f hf g hg => H.inlConditionGtMin hf hg)
    (fun f hf g hg => H.inlConditionGtMax hf hg) fun v x y => ?_
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨.const _ (v x), H.repEqC _, rfl, rfl⟩
  have lift : ∀ z : AddCircle ((p : ℝ) - 1), ∃ μ ∈ Ico (1 : ℝ) p, (μ : AddCircle ((p : ℝ) - 1)) = z := fun z =>
    ⟨_, by simpa using (AddCircle.equivIco _ 1 z).2, (AddCircle.equivIco _ 1).symm_apply_apply z⟩
  obtain ⟨μ, hμ, rfl⟩ := lift x
  obtain ⟨ν, hν, rfl⟩ := lift y
  have hl : 0 < 2 * μ / (p + 1) := div_pos (by linarith [hμ.1]) (by positivity)
  have hDivPosIdentity_3 : stepBoundOnePoint p (2 * μ / (p + 1)) ν ≠ 0 := fun e => hxy (by rw [(addIff_32 hμ hν).1 e])
  refine ⟨.const _ (v μ) + ((v ν - v μ) / stepBoundOnePoint p (2 * μ / (p + 1)) ν) • addCircle hl.le,
    H.repIdentity_2 (H.repEqC _) (H.repIdentity _ ((H.inlCondition_17 hl).congr fun _ h => addCircle_3 _ h)), ?_, ?_⟩
  · change v μ + _ * addCircle hl.le μ = _
    rw [addCircle_3 _ hμ, (addIff_32 hμ hμ).2 rfl, mul_zero, add_zero]
  · change v μ + _ * addCircle hl.le ν = _
    rw [addCircle_3 _ hν, div_mul_cancel₀ _ hDivPosIdentity_3, add_sub_cancel]

theorem ClosedImpl.genEqAeval (H : ClosedImpl R) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
    (γ γ' : BoundedWeight (p := p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ δ', R δ δ' ∧ ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  obtain ⟨θ, ⟨δ, δ', hR, hθ⟩, hε⟩ := integralStrictBound (a := 1) _ H.closureEqTop (m := m)
    (by rwa [add_sub_cancel]) (γ.2.1.coe_nnreal_real.sub γ'.2.1.coe_nnreal_real) (C := C + C') (fun μ hμ => by
      rw [add_sub_cancel] at hμ
      have h₁ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
      have h₂ : (γ'.1 μ : ℝ) ≤ C' := hC' ⟨μ, hμ, rfl⟩
      refine (abs_sub _ _).trans ?_
      rw [NNReal.abs_eq, NNReal.abs_eq]
      exact add_le_add h₁ h₂) hε
  refine ⟨δ, δ', hR, lt_of_eq_of_lt (integral_congr_ae ?_) hε⟩
  exact (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono fun μ hμ => by simp only [← hθ μ hμ, Pi.sub_apply]

end ArithmeticProofFramework.ResidueGeometry.IsFiniteMeasureLogbTheory
