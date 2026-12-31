import Conjectures.EdgePublic.TothHiddenClockThreshold.ContApprox
import Conjectures.EdgePublic.TothHiddenClockThreshold.NecGrid
namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel SymRankBasics MeasureTheory Filter Topology
open scoped Classical
noncomputable section

private lemma sup_abs {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {Y : W → ℝ} {C : ℝ} (h : ∀ w, |Y w| ≤ C) : |∫ w, Y w ∂ρ| ≤ C := by
  have ht : ∀ᵐ w ∂ρ, ‖Y w‖ ≤ C := ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (h _)
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const ht

private lemma scaled_bl (F : (ℕ → ℝ) → ℝ) (hF : ∀ x, |F x| ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y (r : ℝ), (∀ i, |x i - y i| ≤ r) → |F x - F y| ≤ L*r) :
    bl (fun x => F x/(1+L)) := by
  have hp : 0 < 1+L := by positivity
  constructor
  · intro x
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact (hF x).trans (le_add_of_nonneg_right hL)
  intro x y r hr
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith [h x y r hr,(abs_nonneg _).trans (hr 0)]

set_option maxHeartbeats 600000 in
theorem extend_cont {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → ℕ → ℝ} (hP : Measurable P)
    (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (S : ∀ l, W → Equiv.Perm (X d l))
    (hm : ∀ l (F : Equiv.Perm (X d l) → ℝ), Measurable (fun w => F (S l w)))
    (g : ℕ → W → ℝ) (hg : ∀ l, Measurable (g l) ∧ ∀ w, |g l w| ≤ 1)
    (hbl : ∀ f : (ℕ → ℝ) → ℝ, bl f → Measurable f →
      Tendsto (fun l => ∫ w, g l w * (f (ranks d l (S l w)) -
        ∫ θ, f (fun i => η * P θ i) ∂ν) ∂ρ) atTop (𝓝 0))
    (f : (ℕ → ℝ) → ℝ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    Tendsto (fun l => ∫ w, g l w * (f (ranks d l (S l w)) -
      ∫ θ, f (fun i => η * P θ i) ∂ν) ∂ρ) atTop (𝓝 0) := by
  let R (θ : Θ) (i : ℕ) := η * P θ i
  have hRm : Measurable R := measurable_pi_iff.mpr fun i =>
    measurable_const.mul ((measurable_pi_apply i).comp hP)
  have hR (θ i) : R θ i ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨e,h⟩ := (hp θ).2
    unfold R
    rw [h]
    have hr := Usha409.stickRemainder (hu θ) (e i)
    have hs : U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (hu θ _).1.le hr.1,
        (mul_le_of_le_one_right (hu θ _).1.le hr.2).trans (hu θ _).2.le⟩
    exact ⟨mul_nonneg hη hs.1,(mul_le_of_le_one_right hη hs.2).trans hη1⟩
  let I (F : (ℕ → ℝ) → ℝ) := ∫ θ, F (R θ) ∂ν
  let Z (F : (ℕ → ℝ) → ℝ) (l : ℕ) (w : W) :=
    g l w * (F (ranks d l (S l w)) - I F)
  have hInt (F) (hF : Continuous F) (hB : ∀ x, |F x| ≤ (1:ℝ)) :
      Integrable (fun θ => F (R θ)) ν :=
    Integrable.of_bound (hF.measurable.comp hRm).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hB _))
  have hZ (F) (hB : ∀ x, |F x| ≤ (1:ℝ)) (l) : Integrable (Z F l) ρ := by
    have h : Measurable (Z F l) := (hg l).1.mul
      ((hm l (fun σ => F (ranks d l σ))).sub measurable_const)
    refine Integrable.of_bound h.aestronglyMeasurable (1+|I F|) (ae_of_all _ fun w => ?_)
    unfold Z
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((hg l).2 w)).trans
      ((abs_sub _ _).trans (add_le_add (hB _) le_rfl))
  change Tendsto (fun l => ∫ w, Z f l w ∂ρ) atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨F,L,hL,hF,hb',hl,hclose⟩ := testApprox f hf 1 hb (ε/4) (by positivity)
  have hlim : Tendsto (fun l => ∫ w, Z F l w ∂ρ) atTop (𝓝 0) := by
    have h := hbl _ (scaled_bl F hb' hL hl) (hF.measurable.div_const _)
    have he := h.mul_const (1+L)
    rw [zero_mul] at he
    refine he.congr' (Eventually.of_forall fun l => ?_)
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    unfold Z I R
    dsimp only
    rw [integral_div, ← sub_div, ← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]
  have hi : |I f - I F| ≤ ε/4 := by
    unfold I
    rw [← integral_sub (hInt f hf hb) (hInt F hF hb')]
    exact sup_abs fun θ => hclose _ (hR θ)
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)] with l hl'
  rw [Real.dist_eq,sub_zero] at hl' ⊢
  have hz : |(∫ w, Z f l w ∂ρ) - ∫ w, Z F l w ∂ρ| ≤ ε/2 := by
    rw [← integral_sub (hZ f hb l) (hZ F hb' l)]
    refine sup_abs fun w => ?_
    unfold Z
    rw [← mul_sub,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ((hg l).2 w)).trans ?_
    rw [sub_sub_sub_comm]
    have hx := hclose _ (rank_cube (S l w))
    exact (abs_sub _ _).trans ((add_le_add hx hi).trans_eq (by ring))
  linarith [abs_sub_abs_le_abs_sub (∫ w, Z f l w ∂ρ) (∫ w, Z F l w ∂ρ)]

end
end Hide801
