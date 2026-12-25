module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology BoundedContinuousFunction
noncomputable section
namespace ArithmeticProofFramework.IsProbabilityMeasureMemLpTheory

section charFunDualInProof_2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : ℕ → Measure E} {measureInProof_22 : Measure E}
  [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure measureInProof_22]

theorem tendstoGtAtTop_38
    (h : ∀ L : StrongDual ℝ E, Tendsto (fun i => charFunDual (ν i) L) atTop (𝓝 (charFunDual measureInProof_22 L)))
    (g : E →ᵇ ℝ) : Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂measureInProof_22)) := by
  set e := toEuclidean (E := E)
  have he : Measurable e := e.continuous.measurable
  have hE : TendstoInDistribution (fun _ : ℕ => (e : E → _)) atTop e ν measureInProof_22 := by
    refine .of_tendsto_charFun (fun _ => he.aemeasurable) he.aemeasurable fun t => ?_
    have hmapImpl (ρ : Measure E) : charFun (ρ.map e) t =
        charFunDual ρ ((InnerProductSpace.toDualMap ℝ _ t).comp (e : E →L[ℝ] _)) := by
      rw [charFun_eq_charFunDual_toDualMap, ← charFunDual_map]
      rfl
    simpa only [hmapImpl] using h _
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hE.tendsto
    (g.compContinuous ⟨e.symm, e.symm.continuous⟩)
  have hback (ρ : Measure E) :
      ∫ y, (g.compContinuous ⟨e.symm, e.symm.continuous⟩) y ∂ρ.map e = ∫ z, g z ∂ρ := by
    rw [integral_map he.aemeasurable (BoundedContinuousFunction.continuous _).aestronglyMeasurable]
    simp
  simpa only [ProbabilityMeasure.coe_mk, hback] using hw

end charFunDualInProof_2

section charFunDualInProof

def aevalEqRange (R a : ℝ) : ℝ := max (-R) (min R a)

theorem rBound_20 {R : ℝ} (hR : 0 ≤ R) (a : ℝ) : |aevalEqRange R a| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem subLePow_2 {R : ℝ} (hR : 0 < R) (a : ℝ) : |a - aevalEqRange R a| ≤ a ^ 2 / R := by
  rw [le_div_iff₀ hR, aevalEqRange]
  rcases le_total a R with h | h
  · rcases le_total (-R) a with h' | h'
    · rw [min_eq_right h, max_eq_right h', sub_self, abs_zero, zero_mul]
      positivity
    · rw [min_eq_right h, max_eq_left h', abs_of_nonpos (by linarith)]
      nlinarith
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {f : E → ℝ}

def ofNormedAddCommGroupContinuous (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) : E →ᵇ ℝ :=
  ofNormedAddCommGroup (fun z => aevalEqRange R (f z)) (continuous_const.max (continuous_const.min hf)) R
    fun z => rBound_20 hR (f z)

theorem integralSubIntegrable (hf : Continuous f) {R : ℝ} (hR : 0 < R) (ρ : Measure E)
    [IsProbabilityMeasure ρ] (h2 : MemLp f 2 ρ) :
    |∫ z, f z ∂ρ - ∫ z, ofNormedAddCommGroupContinuous hf hR.le z ∂ρ| ≤ (∫ z, f z ^ 2 ∂ρ) / R := by
  rw [← integral_sub (h2.integrable one_le_two) (BoundedContinuousFunction.integrable ρ _), ← integral_div,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (h2.integrable_sq.div_const R) (ae_of_all _ fun z => subLePow_2 hR (f z))

theorem tendstoGtAtTop_35 {ν : ℕ → Measure E} {measureInProof_22 : Measure E}
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure measureInProof_22]
    (hw : ∀ g : E →ᵇ ℝ, Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂measureInProof_22)))
    (hf : Continuous f) (h2 : ∀ i, MemLp f 2 (ν i)) (memLpInProof_10 : MemLp f 2 measureInProof_22) {B : ℝ}
    (hB : ∀ i, ∫ z, f z ^ 2 ∂ν i ≤ B) : Tendsto (fun i => ∫ z, f z ∂ν i) atTop (𝓝 (∫ z, f z ∂measureInProof_22)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set B₀ := ∫ z, f z ^ 2 ∂measureInProof_22
  have hlim : Tendsto (fun R : ℝ => (B + B₀) / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨R, hValueNonneg_84, hR⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and (eventually_gt_atTop 0)).exists
  filter_upwards [Metric.tendsto_nhds.1 (hw (ofNormedAddCommGroupContinuous hf hR.le)) _ (half_pos hε)] with i hi
  have h₁ := (integralSubIntegrable hf hR (ν i) (h2 i)).trans (div_le_div_of_nonneg_right (hB i) hR.le)
  have h₀ := integralSubIntegrable hf hR measureInProof_22 memLpInProof_10
  rw [add_div] at hValueNonneg_84
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₀ h₁
  constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2, hi.1, hi.2]

end charFunDualInProof

end ArithmeticProofFramework.IsProbabilityMeasureMemLpTheory
