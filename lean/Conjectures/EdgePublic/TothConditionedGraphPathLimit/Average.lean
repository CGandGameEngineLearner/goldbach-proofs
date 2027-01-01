import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Shared
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.End
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.ProductLaw

noncomputable section
open TothPTL MeasureTheory GPathBridge Filter Topology
open scoped Classical
namespace GPath

variable {d r : ℕ}

theorem value_bound (s : Scene d r) (R : RWData d) (j : J r)
    {f : U d r → ℝ} (hf : Test f) (ω : s.I.Ω) : |s.value R j f ω| ≤ 1 := by
  have h : ∀ᵐ ξ ∂s.law R j ω, ‖f (s.refPath R j ω ξ)‖ ≤ 1 :=
    ae_of_all _ fun ξ => by simpa only [Real.norm_eq_abs] using hf.2.1 (s.refPath R j ω ξ)
  simpa [Scene.value] using norm_integral_le_of_norm_le_const h

private lemma near_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    {A : Set Ω} (ha : MeasurableSet A) {c ε : ℝ} (he : 0 < ε)
    (h : ∀ x ∉ A, |g x - c| < ε) :
    |(∫ x, g x ∂μ) - c| ≤ ε + μ.real A * (1+|c|) := by
  have hg' : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa using hb x)
  have h₀ : Integrable (fun _ : Ω => ε) μ := integrable_const _
  have h₁ : Integrable (A.indicator fun _ : Ω => 1+|c|) μ := (integrable_const _).indicator ha
  have hx : ∀ᵐ x ∂μ, ‖g x - c‖ ≤ ε + A.indicator (fun _ => 1+|c|) x := by
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    by_cases hA : x ∈ A
    · rw [Set.indicator_of_mem hA]
      linarith [abs_sub (g x) c,hb x]
    rw [Set.indicator_of_notMem hA, add_zero]
    exact (h x hA).le
  have hm := norm_integral_le_of_norm_le (h₀.add h₁) hx
  simp only [Pi.add_apply] at hm
  rw [integral_sub hg' (integrable_const _), integral_add h₀ h₁,
    integral_indicator_const _ ha,smul_eq_mul] at hm
  simpa using hm

private lemma choose_point {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G D : Ω → Prop) :
    ∃ x, ((∃ y, G y) → G x) ∧ ((∃ y, G y ∧ D y) → D x) := by
  by_cases h : ∃ y, G y ∧ D y
  · obtain ⟨x,hx,hx'⟩ := h
    exact ⟨x,fun _ => hx,fun _ => hx'⟩
  by_cases h' : ∃ y, G y
  · obtain ⟨x,hx⟩ := h'
    exact ⟨x,fun _ => hx,fun h'' => (h h'').elim⟩
  obtain ⟨x,_⟩ := nonempty_of_measure_ne_zero (μ:=μ) (s:=Set.univ) (by simp)
  exact ⟨x,fun h'' => (h' h'').elim,fun h'' => (h h'').elim⟩

theorem average_limit (hd : 3 ≤ d) (R : RWData d)
    (κ : Measure (U d r)) [IsProbabilityMeasure κ] {z : Fin r → Y d} (j : J r)
    {f : U d r → ℝ} (hf : Test f) (s : ℕ → Scene d r) (hv : ∀ n, (s n).Valid)
    (hb : Tendsto (fun n => (s n).β) atTop atTop)
    (hh : Tendsto (fun n => (s n).h/(s n).β) atTop (𝓝 0))
    (hmeas : ∀ n, Measurable ((s n).value R j f))
    (hprod : ∀ {η : ℕ → ℝ}, Tendsto η atTop (𝓝 0) → ∀ ω : ∀ n, (s n).I.Ω,
      (∀ᶠ n in atTop, (s n).Good j (η n) (ω n)) →
        Tendsto (fun n => (s n).value R j f (ω n)) atTop (𝓝 (expected κ z j f))) :
    Tendsto (fun n => ∫ ω, (s n).value R j f ω ∂(s n).I.μ) atTop (𝓝 (expected κ z j f)) := by
  obtain ⟨η,hη,hbad⟩ := good_limit hd R j s hv hb hh
  let c := expected κ z j f
  have exists_good : ∀ᶠ n in atTop, ∃ ω, (s n).Good j (η n) ω := by
    filter_upwards [hbad.eventually (gt_mem_nhds zero_lt_one)] with n hn
    by_contra h
    have h' : {ω | ¬(s n).Good j (η n) ω} = Set.univ :=
      Set.eq_univ_of_forall (fun ω hω => h ⟨ω,hω⟩)
    rw [h',probReal_univ] at hn
    exact lt_irrefl _ hn
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let D := fun (n : ℕ) (ω : (s n).I.Ω) => ε/2 ≤ |(s n).value R j f ω - c|
  choose ω hgood hw using fun n => choose_point (s n).I.μ ((s n).Good j (η n)) (D n)
  have hω := hprod hη ω (exists_good.mono hgood)
  have htail := hbad.mul_const (1+|c|)
  rw [zero_mul] at htail
  filter_upwards [Metric.tendsto_nhds.mp hω (ε/2) (half_pos he),
    htail.eventually (gt_mem_nhds (half_pos he))] with n hn hsmall
  rw [Real.dist_eq] at hn ⊢
  have hu : ∀ x ∉ {x | ¬(s n).Good j (η n) x}, |(s n).value R j f x - c| < ε/2 := by
    intro x hx
    exact lt_of_not_ge fun hd => hn.not_ge (hw n ⟨x,not_not.mp hx,hd⟩)
  refine lt_of_le_of_lt (near_integral (μ:=(s n).I.μ) (hmeas n) (value_bound _ R j hf)
    (good_meas _ _ _) (half_pos he) hu) ?_
  exact (add_lt_add_right hsmall (ε/2)).trans_eq (add_halves ε)

end GPath
end
