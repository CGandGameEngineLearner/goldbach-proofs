import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Perturb
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Joint

noncomputable section
namespace GLim.Perturbation
open MeasureTheory Set Filter Topology

variable {A r t d : ℝ} {X : Type} [MeasurableSpace X]
variable {ρ : Measure X} [IsProbabilityMeasure ρ] {V : X → ℝ}

def guardCost (A r t : ℝ) :=
  if (Z+2)*r < t then max (Real.log (t-(Z+1)*r)^2) (Real.log (t+(Z+1)*r)^2)
  else budget (A+Z*r) r

lemma guardCost_meas (A r : ℝ) : Measurable (guardCost A r) := by
  unfold guardCost
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((measurable_id.sub measurable_const).log.pow_const 2).max
      ((measurable_id.add measurable_const).log.pow_const 2)) measurable_const

lemma guardCost_nn (A r t : ℝ) : 0 ≤ guardCost A r t := by
  unfold guardCost
  split
  · exact le_max_of_le_left (sq_nonneg _)
  exact budget_nn _ _

lemma envelope_near {u : ℝ} (hr : 0 < r) (hu : u ≤ A) (hd : |u-t| ≤ r) :
    envelope A r u ≤ guardCost A r t := by
  have hz := mul_pos Zp hr
  have h := abs_le.mp hd
  unfold guardCost
  split
  · rw [envelope,ite_eq_left (show (Z+1)*r < u by linarith)]
    exact max_le (intermediate (by linarith) (by linarith) (by linarith))
      (intermediate (by linarith) (by linarith) (by linarith))
  exact envelope_le hr hu

lemma guardCost_limit (A : ℝ) (ht : 0 < t) :
    Tendsto (fun r => guardCost A r t) (𝓝 0) (𝓝 (Real.log t ^ 2)) := by
  have h : ContinuousAt (fun r => max (Real.log (t-(Z+1)*r)^2)
      (Real.log (t+(Z+1)*r)^2)) 0 := by
    fun_prop (disch := simpa using ht.ne')
  have h' : ∀ᶠ r : ℝ in 𝓝 0, (Z+2)*r < t :=
    (show Continuous (fun r : ℝ => (Z+2)*r) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using ht))
  have hl : Tendsto (fun r => max (Real.log (t-(Z+1)*r)^2) (Real.log (t+(Z+1)*r)^2))
      (𝓝 0) (𝓝 (Real.log t ^ 2)) := by simpa using h.tendsto
  exact hl.congr' (h'.mono fun r hr => (ite_eq_left hr).symm)

def majorant (A t : ℝ) :=
  ((A+Z)^2 + 4*Real.log (Z+2)^2 + 4*tail) + 4*Real.log t^2

lemma guardCost_le (hA : 0 ≤ A) (hr : 0 < r) (hr₁ : r ≤ 1) (ht : 0 < t) :
    guardCost A r t ≤ majorant A t := by
  have hz := Zp
  have hp : 0 < Z+2 := by linarith
  have hb (x : ℝ) (hx : 0 < x) (hx₁ : t ≤ (Z+2)*x) (hx₂ : x ≤ (Z+2)*t) :
      Real.log x^2 ≤ majorant A t := by
    have h₁ := Real.log_le_log ht hx₁
    have h₂ := Real.log_le_log hx hx₂
    rw [Real.log_mul hp.ne' hx.ne'] at h₁
    rw [Real.log_mul hp.ne' ht.ne'] at h₂
    have h : (Real.log x - Real.log t)^2 ≤ Real.log (Z+2)^2 :=
      sq_le_sq' (by linarith) (by linarith)
    unfold majorant
    linarith only [h,sq_nonneg (Real.log x-2*Real.log t),sq_nonneg (A+Z),tail_nn,
      sq_nonneg (Real.log t),sq_nonneg (Real.log (Z+2))]
  unfold guardCost
  split
  · rename_i hbig
    have hv : 0 < (Z+1)*r := by positivity
    have hw := mul_le_mul_of_nonneg_left
      (show r ≤ t-(Z+1)*r by linarith) (show 0 ≤ Z+1 by linarith)
    have hw' := mul_pos hz ht
    have hw'' := mul_pos hp hv
    exact max_le (hb _ (by linarith) (by linarith) (by linarith))
      (hb _ (by linarith) (by linarith) (by linarith))
  rename_i hsmall
  have h₁ := Real.log_le_log ht (le_of_not_gt hsmall)
  rw [Real.log_mul hp.ne' hr.ne'] at h₁
  have h₂ := Real.log_nonpos hr.le hr₁
  have h₃ := pow_le_pow_left₀ (by linarith : 0 ≤ -Real.log r)
    (by linarith : -Real.log r ≤ Real.log (Z+2)-Real.log t) 2
  have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ A+Z*r)
    (by nlinarith : A+Z*r ≤ A+Z) 2
  unfold budget majorant
  linarith only [h₃,h₄,sq_nonneg (Real.log (Z+2) + Real.log t)]

lemma majorant_int (A : ℝ) (hi : Integrable (fun x => Real.log (V x)^2) ρ) :
    Integrable (fun x => majorant A (V x)) ρ :=
  (integrable_const _).add (hi.const_mul 4)

lemma guardCost_int (hA : 0 ≤ A) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hm : Measurable V) (hp : ∀ᵐ x ∂ρ, 0 < V x)
    (hi : Integrable (fun x => Real.log (V x)^2) ρ) :
    Integrable (fun x => guardCost A r (V x)) ρ := by
  refine (majorant_int A hi).mono' ((guardCost_meas _ _).comp hm).aestronglyMeasurable ?_
  filter_upwards [hp] with x hx
  rw [Real.norm_of_nonneg (guardCost_nn _ _ _)]
  exact guardCost_le hA hr hr₁ hx

theorem guardCost_integral_limit (hA : 0 ≤ A)
    (hm : Measurable V) (hp : ∀ᵐ x ∂ρ, 0 < V x)
    (hi : Integrable (fun x => Real.log (V x)^2) ρ) :
    Tendsto (fun r => ∫ x, guardCost A r (V x) ∂ρ) (𝓝[>] 0)
      (𝓝 (∫ x, Real.log (V x)^2 ∂ρ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => majorant A (V x))
    (.of_forall fun r => ((guardCost_meas _ _).comp hm).aestronglyMeasurable) ?_
    (majorant_int A hi) (hp.mono fun _ hx => (guardCost_limit A hx).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with r hr hr₁
  filter_upwards [hp] with x hx
  rw [Real.norm_of_nonneg (guardCost_nn _ _ _)]
  exact guardCost_le hA hr (le_of_lt hr₁) hx

def Patchable (ρ : Measure X) (V : X → ℝ) (A : ℝ) : Prop :=
  ∀ r β : ℝ, 0 < r → 0 < β → ∃ N : ℕ, ∀ n ≥ N, ∃ shift : X × Y → X,
    Measurable shift ∧ (∀ y, MeasurePreserving (fun a => shift (a,y)) ρ ρ) ∧
    ∃ bad : Set Y, MeasurableSet bad ∧ μ.real bad ≤ β ∧ ∀ a : X, ∃ f : Y → ℂ,
      Chart n f ∧ Measurable f ∧ (∀ y, ‖f y‖ ≤ A) ∧
      ∀ y ∉ bad, |‖f y‖ - V (shift (a,y))| ≤ r

lemma select_shift {shift : X × Y → X} (hm : Measurable shift)
    (hs : ∀ y, MeasurePreserving (fun a => shift (a,y)) ρ ρ)
    {L : X → ℝ} (hi : Integrable L ρ) :
    ∃ a, Integrable (fun y => L (shift (a,y))) μ ∧
      (∫ y, L (shift (a,y)) ∂μ) ≤ ∫ x, L x ∂ρ := by
  have h : MeasurePreserving shift (ρ.prod μ) ρ := by
    refine ⟨hm, ?_⟩
    ext s hms
    rw [Measure.map_apply hm hms, Measure.prod_apply_symm (hm hms)]
    have he (y : Y) : ρ ((fun a => (a,y)) ⁻¹' (shift ⁻¹' s)) = ρ s :=
      (hs y).measure_preimage hms.nullMeasurableSet
    simp only [he,lintegral_const,measure_univ,mul_one]
  have hj := h.integrable_comp_of_integrable hi
  obtain ⟨a,ha,hl⟩ :=
    exists_notMem_null_le_integral hj.integral_prod_left (ae_iff.mp hj.prod_right_ae)
  refine ⟨a, not_not.mp ha, hl.trans_eq ?_⟩
  rw [← integral_prod _ hj]
  have hi' : AEStronglyMeasurable L (Measure.map shift (ρ.prod μ)) := by
    rw [h.map_eq]
    exact hi.aestronglyMeasurable
  exact (integral_map hm.aemeasurable hi').symm.trans (by rw [h.map_eq])

lemma collar_integral {f : Y → ℂ} (hr : 0 < r) (hm : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ A) {g : Y → ℝ} (hi : Integrable (fun y => guardCost A r (g y)) μ)
    {bad : Set Y} (hbad : MeasurableSet bad) (hg : ∀ y ∉ bad, |‖f y‖ - g y| ≤ r) :
    (∫ y, envelope A r ‖f y‖ ∂μ) ≤
    (∫ y, guardCost A r (g y) ∂μ) + μ.real bad * budget (A+Z*r) r := by
  let B := budget (A+Z*r) r
  have hj := (integrable_const (μ := μ) B).indicator hbad
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hbad, ← integral_add hi hj]
  refine integral_mono (envelope_int hr hm hb) (hi.add hj) fun y => ?_
  change envelope A r ‖f y‖ ≤ guardCost A r (g y) + bad.indicator (fun _ => B) y
  by_cases hy : y ∈ bad
  · rw [indicator_of_mem hy]
    exact (envelope_le hr (hb y)).trans (le_add_of_nonneg_left (guardCost_nn _ _ _))
  rw [indicator_of_notMem hy,add_zero]
  exact envelope_near hr (hb y) (hg y hy)

theorem sections (hA : 0 ≤ A) (hm : Measurable V) (hp : ∀ᵐ x ∂ρ, 0 < V x)
    (hi : Integrable (fun x => Real.log (V x)^2) ρ)
    (hd : (∫ x, Real.log (V x)^2 ∂ρ) ≤ d)
    (hpatch : Patchable ρ V A) : Power.Sections d := by
  intro ε hε
  have hh := (guardCost_integral_limit hA hm hp hi).eventually
    (gt_mem_nhds (show (∫ x, Real.log (V x)^2 ∂ρ) < d+ε/2 by linarith))
  obtain ⟨r,hr,hr₁,hl⟩ := (show ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 < r ∧ r ≤ 1 ∧ (∫ x, guardCost A r (V x) ∂ρ) < d+ε/2 from by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),hh]
      with r hr hr₁ hl using ⟨hr,le_of_lt hr₁,hl⟩).exists
  let B := budget (A+Z*r) r
  have hb : 0 ≤ B := budget_nn _ _
  let β := ε/2/(B+1)
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨N,hN⟩ := hpatch r β hr hβ
  refine ⟨max 1 N,A+Z*r,fun n hn => ?_⟩
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨shift,hs,hs',bad,hbad,hb',hf⟩ := hN n hn₂
  obtain ⟨a,ha,ha'⟩ := select_shift hs hs' (guardCost_int hA hr hr₁ hm hp hi)
  obtain ⟨f,hc,hfm,hfb,hg⟩ := hf a
  obtain ⟨S,hS,_,hSb,hSp,hSi,hSl⟩ := perturb hn₁ hr hc hfm hfb
  have hc' := collar_integral (g := fun y => V (shift (a,y))) hr hfm hfb ha hbad hg
  refine ⟨S,hS,hSb,hSp,hSi,hSl.trans (hc'.trans ?_)⟩
  have ht : μ.real bad * B ≤ ε/2 := calc
    _ ≤ β*(B+1) := mul_le_mul hb' (by linarith) hb hβ.le
    _ = _ := div_mul_cancel₀ _ (by positivity : B+1 ≠ 0)
  unfold B at ht
  linarith

end GLim.Perturbation
end
