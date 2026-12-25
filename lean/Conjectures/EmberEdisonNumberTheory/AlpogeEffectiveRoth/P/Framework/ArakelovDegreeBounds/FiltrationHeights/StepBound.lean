module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace StepLogCondition
variable {L : Type} [CompleteRankLattice L] {y : L2Filtration L} {δ R R' : ℝ}

theorem existsComputableEffectiveCase (hy : StepLogCondition y δ R) : y.LowStepFtopData R :=
  ⟨fun _ ha => top_le_iff.1 (hy.2.1 ▸ y.anti ha), hy.2.2⟩

theorem lowLeRfl (h : ∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) (hR : y.LowStepFtopData R) : StepLogCondition y δ R :=
  ⟨h, hR.low _ le_rfl, hR.high⟩

theorem lowNegLeNeg (hy : StepLogCondition y δ R) (h : R ≤ R') : StepLogCondition y δ R' :=
  ⟨hy.1, hy.existsComputableEffectiveCase.low _ (neg_le_neg h), fun a ha => hy.2.2 a (h.trans_lt ha)⟩

theorem leOrGtNegDiv (hδ : 0 < δ) (hy : StepLogCondition y δ R) : StepLogCondition y δ (⌊R / δ⌋₊ * δ) := by
  rcases le_or_gt 0 R with hR | hR
  · refine ⟨hy.1, ?_, fun a ha => ?_⟩
    · rw [← hy.2.1, hy.1 (-R), neg_div, Int.ceil_neg, ← Int.natCast_floor_eq_floor (div_nonneg hR hδ.le)]
      simp [mul_comm]
    · rw [hy.1 a]
      refine hy.2.2 _ ?_
      have h₁ : ((⌊R / δ⌋₊ : ℤ) : ℝ) < a / δ := by rwa [lt_div_iff₀ hδ]
      have h₂ : ((⌊R / δ⌋₊ : ℤ) : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast Int.lt_ceil.2 h₁
      have h₃ := Nat.lt_floor_add_one (R / δ)
      rw [gt_iff_lt, ← div_lt_iff₀' hδ]
      exact h₃.trans_le h₂
  · exact hy.lowNegLeNeg (hR.le.trans (by positivity))

theorem finiteDimensionalFieldRange (hδ : 0 < δ) (hy : StepLogCondition y δ R) : (range y.step).Finite := by
  refine (((finite_Icc ⌈-R / δ⌉ ⌈R / δ⌉).image fun k : ℤ => y.step (δ * k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · simp [hy.existsComputableEffectiveCase.low a h₁]
  rcases le_or_gt a R with h₂ | h₂
  · refine .inr (.inr ⟨⌈a / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, (hy.1 a).symm⟩) <;> gcongr
  · simp [hy.2.2 a h₂]

theorem isometryOfDistEq {L' : Type} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) (hy : StepLogCondition y δ R) :
    StepLogCondition (L2Filtration.mapRankPreserving f hvImpl ht y) δ R := by
  refine ⟨fun a => congrArg f (hy.1 a), (congrArg f hy.2.1).trans ht, fun a ha => ?_⟩
  rw [L2Filtration.stepIdentity_2, hy.2.2 a ha]
  exact CompleteRankLattice.aEqBot_2 (by rw [hvImpl, CompleteRankLattice.val_bot])
end StepLogCondition

namespace L2Filtration
variable {L : Type} [CompleteRankLattice L] {y : L2Filtration L} {δ R : ℝ}

theorem inlBoundNatAbs (hδ : 0 < δ) (hR : y.LowStepFtopData R) {θ : ℝ} (hθ : θ ∈ Ico 0 δ) :
    StepLogCondition ((y.discretize δ θ hδ).shift (-θ)) δ (R + 2 * δ) := by
  have step : ∀ a, ((y.discretize δ θ hδ).shift (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  refine .lowLeRfl (fun a => ?_) ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := Int.ceil_lt_add_one (a / δ)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
    exact (step a).trans (hR.low _ (by linarith [hθ.2]))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (step a).trans (hR.high _ (by linarith [hθ.1]))

theorem inlBoundLeStep (hy : (range y.step).Finite) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (hχ : ∀ a, 0 ≤ χ (y.step a)) :
    ∃ θ ∈ Ico 0 δ, ∫ a, χ ((y.discretize δ θ hδ).step a) ≤ ∫ a, χ (y.step a) := by
  obtain ⟨R, hR⟩ := existsHxStep hy
  obtain ⟨r, hr⟩ := exists_nat_ge ((R + 2 * δ) / δ)
  rw [div_le_iff₀ hδ] at hr
  set g : ℝ → ℝ := fun u => χ (y.step (δ * u)) with hg
  have int : Integrable g := (integrableGtStep_3 hy χ h₀ h₁).comp_mul_left' hδ.ne'
  set G : ℝ → ℝ := fun u => ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, g (u + i) with hG
  have hIntegrableOnEqInt : ∀ i : ℤ, IntegrableOn (fun u => g (u + i)) (Ico 0 1) := fun i => (int.comp_add_right i).integrableOn
  have mean : ∫ u in Ico 0 1, G u ≤ ∫ u, g u := by
    rw [hG, integral_finsetSum _ fun i _ => hIntegrableOnEqInt i]
    simp only [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact sum_le_hasSum _ (fun i _ => intervalIntegral.integral_nonneg zero_le_one fun u _ => hχ _)
      int.hasSum_intervalIntegral_comp_add_int
  obtain ⟨u, hu, le⟩ := exists_le_setAverage (μ := volume) (s := Ico (0 : ℝ) 1) (f := G) (by simp) (by simp)
    (integrable_finsetSum _ fun i _ => hIntegrableOnEqInt i)
  have hθ : δ * u ∈ Ico 0 δ := ⟨mul_nonneg hδ.le hu.1, mul_lt_of_lt_one_right hδ hu.2⟩
  refine ⟨δ * u, hθ, ?_⟩
  have sum := (inlBoundNatAbs hδ hR hθ).stepEqIoc hδ χ h₀ h₁ hr
  have fueterPolyaConjectureStatement : δ * ∫ u, g u = ∫ a, χ (y.step a) := by
    rw [hg, Measure.integral_comp_mul_left (fun a => χ (y.step a)), abs_of_pos (inv_pos.2 hδ), smul_eq_mul,
      mul_inv_cancel_left₀ hδ.ne']
  simp only [natAbsEqStep] at sum
  rw [integral_sub_right_eq_self (fun a => χ ((y.discretize δ (δ * u) hδ).step a))] at sum
  rw [setAverage_eq] at le
  rw [sum, ← fueterPolyaConjectureStatement]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (le.trans (by simpa using mean))) hδ.le
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hg, hδ.ne', mul_add]
end L2Filtration

namespace ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F} {δ R : ℝ}
include d

theorem stepBoundInProof_10 (hδ : 0 < δ) (hR : δ ≤ R) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R)
    (hz : StepLogCondition z δ R) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) (w : Nat.Primes → ℝ) (c : ℝ)
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.IsStepGenerated S → A.IsStepGenerated S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.localJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) + ∑' ℓ, w ℓ * A.scalarColumnImage ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have h := d.toRingHomEqFinrank hδ hR xEqZero subringInProof_8 hy hz χ h₀ w c hw e he hχ
  have hy' := hy.leOrGtNegDiv hδ
  have hz' := hz.leOrGtNegDiv hδ
  rw [hy'.stepEqIoc hδ χ h₀ h₁ le_rfl, hz'.stepEqIoc hδ χ h₀ h₁ le_rfl,
    (hy'.box hδ hz').stepEqIoc hδ χ h₀ h₁ (r := 2 * ⌊R / δ⌋₊) (by push_cast; linarith), ← mul_add,
    ← Finset.sum_add_distrib]
  exact_mod_cast h

end ArakelovDegree
end ArithmeticProofFramework
