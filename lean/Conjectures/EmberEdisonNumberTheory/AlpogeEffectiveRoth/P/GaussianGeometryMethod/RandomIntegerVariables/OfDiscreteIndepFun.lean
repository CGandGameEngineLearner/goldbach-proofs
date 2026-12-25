module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ProjectiveVarieties
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.Box

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace ArithmeticProofFramework.Ultralimits

theorem measurableInProof {α : Type} [MeasurableSpace α] {f : MixedSampleSpace → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  have : Nonempty α := ⟨f fun _ => 0⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact Measurable.of_discrete.comp (Measurable.of_eval fun n => measurable_pi_apply n.1)

private theorem locGt_9 (n : MixedAlphabetIndex) : Loc fun ω : MixedSampleSpace => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩

theorem measurableSubmodule (g : subgroupEquiv) : Measurable (g.1 : MixedSampleSpace → MixedSampleSpace) :=
  Measurable.of_eval fun n => measurableInProof ((locGt_9 n).locInProof g⁻¹)

theorem measureEqInfinitePiEq (g : subgroupEquiv) : productUniformMeasure.map g.1 = productUniformMeasure := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hl : Loc fun ω : MixedSampleSpace => ω ∈ (s : Set MixedAlphabetIndex).pi t :=
    ⟨s, fun ω ω' h => propext (forall₂_congr fun n hn => by rw [h n hn])⟩
  have hm : MeasurableSet ((s : Set MixedAlphabetIndex).pi t) := MeasurableSet.pi s.countable_toSet fun n _ => ht n
  have h : productUniformMeasure.real (g.1 ⁻¹' (s : Set MixedAlphabetIndex).pi t) = productUniformMeasure.real ((s : Set MixedAlphabetIndex).pi t) := ResidueGeometry.locIdentity_2 g⁻¹ hl
  rw [Measure.map_apply (measurableSubmodule g) hm,
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h]
  exact Measure.infinitePi_pi _ fun n _ => ht n

instance (z : ℝ) : IsProbabilityMeasure (measureInProof_4 z) := ArithmeticAbelianHeightsCondition_6.isProbabilityMeasureMeasure_3 z

section IsCMConditionUniformBoundsCondition
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
theorem valueNonneg_27 (p q : Measure α) : 0 ≤ fderivEqAdd p q := Real.iSup_nonneg fun _ => abs_nonneg _
theorem absSubCommMeasureEq (p q : Measure α) : fderivEqAdd p q = fderivEqAdd q p := by simp only [fderivEqAdd, abs_sub_comm]
@[simp] theorem valueEqZero_39 (p : Measure α) : fderivEqAdd p p = 0 := by simp [fderivEqAdd]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
theorem realBound (A : Set α) : |p.real A - q.real A| ≤ fderivEqAdd p q := by
  refine le_ciSup (f := fun A : Set α => |p.real A - q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : q.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem addBound_17 : fderivEqAdd p r ≤ fderivEqAdd p q + fderivEqAdd q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (realBound p q A) (realBound q r A))
theorem ciSupLeMapMeasureRealApplyLe (f : α → β) : fderivEqAdd (p.map f) (q.map f) ≤ fderivEqAdd p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact realBound p q _

private theorem eNNRealBound_10 (A : Set α) : p A ≤ q A + ENNReal.ofReal (fderivEqAdd p q) := by
  have h := (abs_sub_le_iff.1 (realBound p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (valueNonneg_27 p q), ofReal_measureReal, ofReal_measureReal] at h₂

private theorem prodBound_21 (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A + (fderivEqAdd p q + fderivEqAdd p' q') := by
  have h₁ : (p.prod p') A ≤ (q.prod p') A + ENNReal.ofReal (fderivEqAdd p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => eNNRealBound_10 p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂ : (q.prod p') A ≤ (q.prod q') A + ENNReal.ofReal (fderivEqAdd p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => eNNRealBound_10 p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (valueNonneg_27 _ _), ENNReal.toReal_ofReal (valueNonneg_27 _ _)] at h₃
  simp only [measureReal_def]
  linarith

theorem prodLeAdd [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    fderivEqAdd (p.prod p') (q.prod q') ≤ fderivEqAdd p q + fderivEqAdd p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    have e : A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := prodBound_21 p q p' q' hA
  have h₂ := prodBound_21 q p q' p' hA
  rw [absSubCommMeasureEq q p, absSubCommMeasureEq q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem measureLeSum [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : fderivEqAdd (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, fderivEqAdd (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], fderivEqAdd (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, fderivEqAdd (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let : Fintype σ := Fintype.ofEquiv τ e.symm
    have h := ciSupLeMapMeasureRealApplyLe (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [ArithmeticAbelianHeightsCondition_6.measureIdentity_11, ArithmeticAbelianHeightsCondition_6.measureIdentity_11] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => fderivEqAdd (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e : ∀ ρ : Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := ciSupLeMapMeasureRealApplyLe ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o : Option σ) => o.elim c.1 c.2
    rw [ArithmeticAbelianHeightsCondition_6.prodEqMeasure, ArithmeticAbelianHeightsCondition_6.prodEqMeasure, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((prodLeAdd _ _ _ _).trans (add_le_add le_rfl (ih _ _)))

theorem realBound_3 {f g : MixedSampleSpace → α} (hf : Loc f) (hg : Loc g) :
    fderivEqAdd (productUniformMeasure.map f) (productUniformMeasure.map g) ≤ productUniformMeasure.real {ω | f ω ≠ g ω} := by
  have key : ∀ (f g : MixedSampleSpace → α) (A : Set α), productUniformMeasure.real (f ⁻¹' A) ≤ productUniformMeasure.real (g ⁻¹' A) + productUniformMeasure.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h : f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (measurableInProof hf) MeasurableSet.of_discrete,
    map_measureReal_apply (measurableInProof hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end IsCMConditionUniformBoundsCondition

theorem measurableGt_2 {σ : Type} {Z : σ → MixedSampleSpace → ℤ} (h : ∀ α, Loc (Z α)) : Measurable fun ω α => Z α ω :=
  Measurable.of_eval fun α => measurableInProof (h α)

theorem realBound_5 {σ : Type} [Fintype σ] (Z Z' : σ → MixedSampleSpace → ℤ) :
    productUniformMeasure.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, productUniformMeasure.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)

theorem indepFunInProof {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : MixedSampleSpace → α} {g : MixedSampleSpace → β} (h : Indep f g) :
    ProbabilityTheory.IndepFun f g productUniformMeasure := by
  have hf := measurableInProof h.1
  have hg := measurableInProof h.2.1
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_singleton fun c => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, map_measureReal_apply (hf.prodMk hg) MeasurableSet.of_discrete,
    map_measureReal_apply hf MeasurableSet.of_discrete, map_measureReal_apply hg MeasurableSet.of_discrete]
  exact h.2.2 c.1 c.2

open Classical in
private theorem measureIdentity_46 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : MixedSampleSpace → ∀ β, ArithmeticAbelianHeightsCondition_6.box (w β)} (hE : IsUniformLocal E) :
    productUniformMeasure.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => measureInProof_4 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurableInProof (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ArithmeticAbelianHeightsCondition_6.measureEqBox]
  by_cases hx : ∀ β, x β ∈ ArithmeticAbelianHeightsCondition_6.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : productUniformMeasure.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

private theorem locEqMeasure {σ τ : Type} [Fintype σ] [Fintype τ] {Z : MixedSampleSpace → σ → ℤ} (h : Loc Z) (w : τ → ℝ) :
    ∃ W : τ → MixedSampleSpace → ℤ, (∀ β, Loc (W β)) ∧ (productUniformMeasure.map (fun ω β => W β ω) = Measure.pi fun β => measureInProof_4 (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z productUniformMeasure := by
  classical
  have : Nonempty (∀ β, ArithmeticAbelianHeightsCondition_6.box (w β)) := ⟨fun β => ⟨0, ArithmeticAbelianHeightsCondition_6.zeroMemBox _⟩⟩
  obtain ⟨E, hE, hi⟩ := ResidueGeometry.isRatLeSqrt (∀ β, ArithmeticAbelianHeightsCondition_6.box (w β)) h
  refine ⟨fun β ω => E ω β, fun β => hE.1.comp fun x => (x β : ℤ), measureIdentity_46 hE, indepFunInProof ?_⟩
  exact hi.mono (fun ω ω' e => by simp only [e]) fun _ _ e => e

theorem realBound_2 {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : MixedSampleSpace → α} (h : Loc f)
    (h' : Loc f') : ∃ g : subgroupEquiv, productUniformMeasure.real {ω | moveVar g f ω ≠ f' ω} ≤ fderivEqAdd (productUniformMeasure.map f) (productUniformMeasure.map f') := by
  obtain ⟨I, hI⟩ := h.evalEqZero h'
  have d : DependsOn f (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg Prod.fst (hI e)
  have d' : DependsOn f' (I : Set MixedAlphabetIndex) := fun _ _ e => congrArg Prod.snd (hI e)
  obtain ⟨g, -, hg⟩ := ResidueGeometry.renamingBound d d' (ε := fderivEqAdd (productUniformMeasure.map f) (productUniformMeasure.map f')) fun A => by
    have := realBound (productUniformMeasure.map f) (productUniformMeasure.map f') A
    rw [map_measureReal_apply (measurableInProof h) MeasurableSet.of_discrete,
      map_measureReal_apply (measurableInProof h') MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩

namespace UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendstoFilter : Tendsto R.J (R.U : Filter ℕ) atTop := R.hJImpl.mono_left R.hU
theorem tendstoFilter_2 {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.mvPolynomialIffHyperfilter f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem limsupENNRealIdentity {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.mvPolynomialIffHyperfilter f = x := h.limUnder_eq

private theorem tendstoMemIcc {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 z)) ∧ 0 ≤ R.logHeightLeFinrank_2 z ∧ R.logHeightLeFinrank_2 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, tendstoFilter.eventually_gt_atTop 0] with i a b hJImpl
    exact ⟨div_nonneg a hJImpl.le, (div_le_iff₀ hJImpl).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 z)) :=
    tendstoFilter_2 (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩

theorem FilterLogCondition.valueNonneg_3 {z} (h : R.FilterLogCondition z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
theorem FilterLogCondition.tendstoGtAtTop_5 {z} (h : R.FilterLogCondition z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 z)) :=
  (tendstoMemIcc h.valueNonneg_3 h.2.choose_spec.2).1
theorem FilterLogCondition.valueNonneg_55 {z} (h : R.FilterLogCondition z) : 0 ≤ R.logHeightLeFinrank_2 z ∧ R.logHeightLeFinrank_2 z < 2 :=
  ⟨(tendstoMemIcc h.valueNonneg_3 h.2.choose_spec.2).2.1,
    (tendstoMemIcc h.valueNonneg_3 h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
theorem tIdentity_2 {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logInProof_17 i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.FilterLogCondition z ∧ R.logHeightLeFinrank_2 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, limsupENNRealIdentity h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), tendstoFilter.eventually_gt_atTop 0]
    with i hi hJImpl
  exact ((div_lt_iff₀ hJImpl).1 hi).le

private theorem FilterExpCondition_2.filterNonneg {u : uniformOnInProof} (h : R.FilterExpCondition_2 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, tendstoFilter.eventually_ge_atTop 0] with i hi hJImpl
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) hJImpl))

theorem FilterExpCondition_2.filterGtLog {u : ℕ → ℕ} (h : R.FilterExpCondition_2 (coeffEqSupport u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 fun i => Real.log (u i))) ∧ 0 ≤ R.logHeightLeFinrank_2 fun i => Real.log (u i) := by
  obtain ⟨C, hC0Impl, hC⟩ := h.filterNonneg
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, tendstoFilter.eventually_ge_atTop 0] with i hi hJImpl
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg hC0Impl hJImpl
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := tendstoMemIcc (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
theorem FilterExpCondition_2.add {u v : uniformOnInProof} (h : R.FilterExpCondition_2 u) (h' : R.FilterExpCondition_2 v) : R.FilterExpCondition_2 (u + v) := by
  obtain ⟨C, hC0Impl, hC⟩ := h.filterNonneg
  obtain ⟨D, hD0, hD⟩ := h'.filterNonneg
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [hC, hD, tendstoFilter.eventually_ge_atTop 1] with i hu hvImpl hJImpl
  have h₁ : Real.exp (C * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₂ : Real.exp (D * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₃ : 2 ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
  have h₄ := abs_add_le (u i : ℝ) (v i)
  rw [Pi.add_apply, Int.cast_add, add_mul, one_mul, Real.exp_add]
  nlinarith [Real.exp_pos ((C + D) * R.J i)]
theorem FilterExpCondition_2.mul {u v : uniformOnInProof} (h : R.FilterExpCondition_2 u) (h' : R.FilterExpCondition_2 v) : R.FilterExpCondition_2 (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu hvImpl
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
theorem FilterExpCondition_2.existsCharZeroIsAlgClosed {u : uniformOnInProof} (h : R.FilterExpCondition_2 u) : R.FilterExpCondition_2 (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
theorem cGt (c : ℤ) : R.FilterExpCondition_2 fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [tendstoFilter.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]

theorem zeroGt : R.FilterRealCondition fun _ => 0 := isBigO_zero _ _
theorem FilterRealCondition.add {δ δ' : ℕ → ℝ} (h : R.FilterRealCondition δ) (h' : R.FilterRealCondition δ') : R.FilterRealCondition fun i => δ i + δ' i := IsBigO.add h h'
theorem FilterRealCondition.algebraMapInProof_6 {δ : ℕ → ℝ} (h : R.FilterRealCondition δ) (c : ℝ) : R.FilterRealCondition fun i => c * δ i := IsBigO.const_mul_left h c
theorem FilterRealCondition.mprInProof {δ : σ → ℕ → ℝ} (h : ∀ α, R.FilterRealCondition (δ α)) : R.FilterRealCondition fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
theorem FilterRealCondition.mono' {δ δ' : ℕ → ℝ} (h : R.FilterRealCondition δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.FilterRealCondition δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
theorem FilterRealCondition.mono {δ δ' : ℕ → ℝ} (h : R.FilterRealCondition δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.FilterRealCondition δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
theorem FilterRealCondition.congr' {δ δ' : ℕ → ℝ} (h : R.FilterRealCondition δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.FilterRealCondition δ' :=
  IsBigO.congr' h e EventuallyEq.rfl

theorem RealCondition_2.reflImpl (Z : submoduleProjectiveVarieties) : R.RealCondition_2 Z Z := by simpa [RealCondition_2] using zeroGt
theorem RealCondition_2.symm {Z Z'} (h : R.RealCondition_2 Z Z') : R.RealCondition_2 Z' Z := by simpa only [RealCondition_2, ne_comm] using h
theorem RealCondition_2.comp {Z Z' : σ → submoduleProjectiveVarieties} (h : ∀ α, R.RealCondition_2 (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.RealCondition_2 (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω := by
  refine (FilterRealCondition.mprInProof h).mono (fun _ => measureReal_nonneg) fun i => ?_
  have hsub :
      {ω : MixedSampleSpace | f i (fun α => Z α i ω) ≠ f i (fun α => Z' α i ω)} ⊆
        {ω | (fun α => Z α i ω) ≠ fun α => Z' α i ω} := by
    intro ω hω
    intro hc
    exact hω (congrArg (f i) hc)
  exact (measureReal_mono (μ := productUniformMeasure) hsub).trans (realBound_5 (Z · i) (Z' · i))

theorem FilterLogCondition_2.symm {Z Z' : σ → submoduleProjectiveVarieties} (h : R.FilterLogCondition_2 Z Z') : R.FilterLogCondition_2 Z' Z :=
  FilterRealCondition.congr' h (Eventually.of_forall fun _ => absSubCommMeasureEq _ _)
theorem monoValueNonneg_3 {Z Z' : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.RealCondition_2 (Z α) (Z' α)) : R.FilterLogCondition_2 Z Z' :=
  (FilterRealCondition.mprInProof h).mono (fun _ => valueNonneg_27 _ _) fun i =>
    (realBound_3 (ResidueGeometry.Loc.productSubmodules (l · i)) (ResidueGeometry.Loc.productSubmodules (l' · i))).trans (realBound_5 (Z · i) (Z' · i))
theorem zeroGtCongrGt {Z : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarietiesImpl) : R.FilterLogCondition_2 (fun α => g • Z α) Z := by
  refine zeroGt.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := productUniformMeasure) (measurableGt_2 (l · i)) (measurableSubmodule (g i)⁻¹)
  rw [measureEqInfinitePiEq] at h
  rw [h]
  exact (valueEqZero_39 _).symm

theorem LocMeasureCondition_2.monoValueNonneg_2 {Z Z' : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.FilterLogCondition_2 Z Z') : R.LocMeasureCondition_2 Z' z :=
  ⟨l', h.2.1, (FilterRealCondition.add hl.symm h.2.2).mono (fun _ => valueNonneg_27 _ _) fun _ => addBound_17 _ _ _⟩
theorem LocMeasureCondition_2.monoValueNonneg {Z Z' : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (h' : R.LocMeasureCondition_2 Z' z) : R.FilterLogCondition_2 Z Z' :=
  (FilterRealCondition.add h.2.2 h'.2.2).mono (fun _ => valueNonneg_27 _ _) fun _ =>
    (addBound_17 _ _ _).trans_eq (congrArg _ (absSubCommMeasureEq _ _))
theorem LocMeasureCondition_2.smul {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (g : ProjectiveVarietiesImpl) : R.LocMeasureCondition_2 (fun α => g • Z α) z :=
  h.monoValueNonneg_2 (fun α i => (h.1 α i).locInProof (g i)) (zeroGtCongrGt h.1 g).symm

theorem LocMeasureCondition_2.measureGt_2 {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => measureInProof_4 (z α i)).map (F i)) := by
  refine FilterRealCondition.mono h.2.2 (fun _ => valueNonneg_27 _ _) fun i => ?_
  have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω α => Z α i ω) (Measure.pi fun α => measureInProof_4 (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (measurableGt_2 (h.1 · i))] at this

theorem LocMeasureCondition_2.comp {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (e : τ ↪ σ) : R.LocMeasureCondition_2 (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [ArithmeticAbelianHeightsCondition_6.measureIdentity_11, Function.comp_apply] using h.measureGt_2 fun _ x β => x (e β)⟩
theorem LocMeasureCondition_2.addGtLog {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (α : σ) : R.MeasureUniformOnCondition (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩

theorem MeasureUniformOnCondition.measureGt {Z z} (h : R.MeasureUniformOnCondition Z z) : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) := by
  simpa only [ArithmeticAbelianHeightsCondition_6.measureIdentity_23] using LocMeasureCondition_2.measureGt_2 h fun _ x => x ()

theorem monoValueNonneg_4 {Z : submoduleProjectiveVarieties} {z} (l : ∀ i, Loc (Z i)) (hz : R.FilterLogCondition z)
    (h : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map (Z i)) (measureInProof_4 (z i))) : R.MeasureUniformOnCondition Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => valueNonneg_27 _ _) fun i => ?_⟩
  have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (measurableInProof (l i)), ArithmeticAbelianHeightsCondition_6.measureIdentity_20] at this

theorem MeasureUniformOnCondition.finitePlaceEqFinrank {Z z} (h : R.MeasureUniformOnCondition Z z) : R.BelowInProof Z fun i => Real.exp (z i) := by
  refine h.measureGt.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := realBound (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (measurableInProof (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (measureInProof_4 _),
    ArithmeticAbelianHeightsCondition_6.measureEqZero_2, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem LocMeasureCondition_2.measureGtMono {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.ProdRealCondition (Z α) (Z ∘ e) := by
  have h₀ := h.measureGt_2 fun _ x => (x α, fun β => x (e β))
  have h₁ := h.measureGt_2 fun _ x => x α
  have h₂ := h.measureGt_2 fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => valueNonneg_27 _ _) fun i => (addBound_17 _ _ _).trans (add_le_add le_rfl ?_)
  rw [ArithmeticAbelianHeightsCondition_6.measureIdentity_18 _ α e he, absSubCommMeasureEq]
  exact prodLeAdd _ _ _ _
theorem ProdRealCondition.comp {Z : submoduleProjectiveVarieties} {V : σ → submoduleProjectiveVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i)) (h : R.ProdRealCondition Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.ProdRealCondition Z fun β i ω => f β i fun α => V α i ω := by
  refine FilterRealCondition.mono h (fun _ => valueNonneg_27 _ _) fun i => ?_
  have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (Z i ω, fun α => V α i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((measurableInProof (l i)).prodMk (measurableGt_2 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurableGt_2 (l' · i))] at this
theorem zeroGtCongr {Z : submoduleProjectiveVarieties} {V : σ → submoduleProjectiveVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) productUniformMeasure) : R.ProdRealCondition Z V := by
  refine zeroGt.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurableInProof (l i)).aemeasurable
    (measurableGt_2 (l' · i)).aemeasurable).1 (h i), valueEqZero_39]
theorem LocMeasureCondition_2.option {V : σ → submoduleProjectiveVarieties} {v} (h : R.LocMeasureCondition_2 V v) {Z z} (hZImpl : R.MeasureUniformOnCondition Z z) (hi : R.ProdRealCondition Z V) :
    R.LocMeasureCondition_2 (fun o : Option σ => o.elim Z V) fun o => o.elim z v := by
  refine ⟨?_, ?_, (FilterRealCondition.add hi (hZImpl.measureGt.add h.2.2)).mono (fun _ => valueNonneg_27 _ _) fun i => ?_⟩
  · rintro (_ | α)
    exacts [hZImpl.1 (), h.1 α]
  · rintro (_ | α)
    exacts [hZImpl.2.1 (), h.2.1 α]
  have h₁ := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (Z i ω, fun α => V α i ω))
    ((measureInProof_4 (z i)).prod (Measure.pi fun α => measureInProof_4 (v α i))) fun c (o : Option σ) => o.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete ((measurableInProof (hZImpl.1 () i)).prodMk (measurableGt_2 (h.1 · i))),
    ArithmeticAbelianHeightsCondition_6.prodEqMeasure] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((addBound_17 _ _ _).trans (add_le_add le_rfl (prodLeAdd _ _ _ _))))
  congr 2
  · funext ω o
    cases o <;> rfl
  · funext o
    cases o <;> rfl

theorem existsProjectiveVarietiesReal {Z Z' : σ → submoduleProjectiveVarieties} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.FilterLogCondition_2 Z Z') : ∃ g : ProjectiveVarietiesImpl, ∀ α, R.RealCondition_2 (g • Z α) (Z' α) := by
  choose g hg using fun i => realBound_2 (ResidueGeometry.Loc.productSubmodules (h · i)) (ResidueGeometry.Loc.productSubmodules (h' · i))
  refine ⟨g, fun α => FilterRealCondition.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)

private theorem measureIdentity_45 {Z : σ → submoduleProjectiveVarieties} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.FilterLogCondition (w β)) :
    ∃ W : τ → submoduleProjectiveVarieties, R.LocMeasureCondition_2 W w ∧ (∀ i, productUniformMeasure.map (fun ω β => W β i ω) = Measure.pi fun β => measureInProof_4 (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) productUniformMeasure := by
  choose W hl hPowEqMatrix hi using fun i => locEqMeasure (ResidueGeometry.Loc.productSubmodules (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, hPowEqMatrix, hi⟩
  simpa only [hPowEqMatrix, valueEqZero_39] using zeroGt

theorem indepFunGt {Z : σ → submoduleProjectiveVarieties} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.FilterLogCondition w) :
    ∃ W : submoduleProjectiveVarieties, R.MeasureUniformOnCondition W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) productUniformMeasure := by
  obtain ⟨W, hW, -, hi⟩ := measureIdentity_45 h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.addGtLog (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem elimGt_3 {Z : σ → submoduleProjectiveVarieties} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.FilterLogCondition (w β)) :
    ∃ W : τ → submoduleProjectiveVarieties, R.LocMeasureCondition_2 W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) productUniformMeasure) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.LocMeasureCondition_2 (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.LocMeasureCondition_2 (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hPowEqMatrix, hi⟩ := measureIdentity_45 h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨?_, ?_, hY.2.2.mono (fun _ => valueNonneg_27 _ _) fun i => ?_⟩⟩
  · rintro (γ | β)
    exacts [hY.1 γ, hW.1 β]
  · rintro (γ | β)
    exacts [hY.2.1 γ, hw β]
  have divisorsImageInr := measurableGt_2 (hY.1 · i)
  have maxInProof_2 := measurableGt_2 (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) productUniformMeasure :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => measureInProof_4 (y γ i)).prod (Measure.pi fun β => measureInProof_4 (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (divisorsImageInr.prodMk maxInProof_2), ArithmeticAbelianHeightsCondition_6.measureIdentity_15,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map divisorsImageInr.aemeasurable maxInProof_2.aemeasurable).1 hind, hPowEqMatrix] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((prodLeAdd _ _ _ _).trans_eq (by rw [valueEqZero_39, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl

private def subgroupSubgroupEquiv (I : Finset MixedAlphabetIndex) : Subgroup subgroupEquiv where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem ProjectiveVarietiesPairwiseCondition.projectiveVarietiesIdentity {ι : Type} {H : ι → Set ProjectiveVarietiesImpl} (h : ProjectiveVarietiesPairwiseCondition H) (a : ι) :
    ∃ K : Subgroup ProjectiveVarietiesImpl, (K : Set ProjectiveVarietiesImpl) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  refine ⟨(Subgroup.pi Set.univ fun i => subgroupSubgroupEquiv (I a i)).comap (MulAut.conj g⁻¹).toMonoidHom, ?_⟩
  rw [hH]
  ext k
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_const, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  rfl
end UltrafilterFilterAtTopUniformOnData

end ArithmeticProofFramework.Ultralimits
