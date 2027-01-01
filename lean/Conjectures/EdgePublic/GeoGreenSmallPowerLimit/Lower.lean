import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.LPTransfer
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.SquareBound
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Joint

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology Real Power Tri
open scoped Real

variable {C α β : ℝ}

namespace Samples
variable (s : Samples C)

def powerAt (j : ℕ) (v : ℝ) := s.power (rate v) j

lemma power_eq (j : ℕ) (v : ℝ) :
    s.powerAt j v = cost (s.u j) ((rate 1*s.n j)*v) := by
  unfold powerAt power cost
  rw [show rate v*s.n j = rate 1*s.n j*v by unfold rate; ring]

lemma power_cont (j : ℕ) : Continuous (s.powerAt j) := by
  rw [funext (s.power_eq j)]
  exact (cost_cont (s.int j)).comp (continuous_const.mul continuous_id)

include s in
lemma Cpos : 0 ≤ C :=
  (integral_nonneg fun _ => sq_nonneg _).trans (s.bd 0)

lemma cut_power (ha : aux) (hα : 0 < α) (_hab : α ≤ β) :
    Tendsto (fun j => ∫ v in Ioc α β, min (profile v/v) (s.powerAt j v/v)) atTop
      (𝓝 (∫ v in Ioc α β, profile v/v)) := by
  have hs : Ioc α β ⊆ Ioi (0:ℝ) := fun _ h => hα.trans h.1
  have hi := profile_int.mono_set hs
  refine tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc α β))
    (fun v => |profile v/v|) (fun j => hi.aestronglyMeasurable.inf
      (((s.power_cont j).measurable.div measurable_id).aestronglyMeasurable)) hi.abs ?_ ?_
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have vp : 0 < v := hs hv
    have hn : 0 ≤ s.powerAt j v / v := div_nonneg (integral_nonneg fun _ => sq_nonneg _) vp.le
    rw [norm_eq_abs,abs_le]
    exact ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans hn),
      (min_le_left _ _).trans (le_abs_self _)⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have vp : 0 < v := hs hv
  refine tendsto_order.2 ⟨fun r hr => ?_,fun r hr => .of_forall fun _ => lt_of_le_of_lt
    (min_le_left _ _) hr⟩
  filter_upwards [s.power_lower vp ha _ ((lt_div_iff₀ vp).mp hr)] with j hj
  exact lt_min hr ((lt_div_iff₀ vp).mpr hj)

include s in
lemma compare (ha : aux) (hα : 0 < α) (hab : α ≤ β)
    {l r : ℝ} (hl : 0 < l) (hlα : l < α) (hr : β < r) :
    4 * (∫ v in Ioc α β, profile v/v) ≤ r*C/(r-β) + l*C/(α-l) := by
  let E (j : ℕ) := 24*C/(rate 1*s.n j)
  have he : Tendsto E atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (s.large'.const_mul_atTop (rate_pos zero_lt_one))
  have hlim := ((tendsto_const_nhds (x := r*C/(r-β) + l*C/(α-l))).add
    (he.div_const β)).add (he.div_const l)
  simp only [zero_div,add_zero] at hlim
  refine le_of_tendsto_of_tendsto' ((s.cut_power ha hα hab).const_mul 4) hlim (fun j => ?_)
  have h₀ := s.Cpos
  have ht := mul_pos (rate_pos zero_lt_one) (s.pos j)
  obtain ⟨h⟩ := square_flow ht (s.int j) (s.sq j) (s.bd j)
  have hb := h.integral (by positivity) hl hlα hab hr
  simp_rw [← s.power_eq, intervalIntegral.integral_of_le hab] at hb
  have hi : IntegrableOn (fun v => s.powerAt j v/v) (Ioc α β) :=
    (ContinuousOn.div (s.power_cont j).continuousOn continuousOn_id
      (fun v (hv : v ∈ Icc α β) => (hα.trans_le hv.1).ne')).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hj : IntegrableOn (fun v => profile v/v) (Ioc α β) :=
    profile_int.mono_set fun _ h => hα.trans h.1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4)) hb
  exact integral_mono (hj.inf hi) hi (fun _ => min_le_right _ _)

include s in
lemma interval_le (ha : aux) (hα : 0 < α) (hab : α ≤ β) :
    4 * (∫ v in Ioc α β, profile v/v) ≤ C := by
  have ht : Tendsto (fun t : ℝ => (β+t)*C/(β+t-β) + (α/t)*C/(α-α/t)) atTop (𝓝 C) := by
    have h₁ := (tendsto_const_nhds (x := β*C)).div_atTop (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
    have h₂ := (tendsto_const_nhds (x := α)).div_atTop (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
    have h := ((tendsto_const_nhds (x := C)).add h₁).add ((h₂.mul_const C).div
      (tendsto_const_nhds.sub h₂) (by simpa using hα.ne'))
    simp only [zero_mul,zero_div,add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [add_sub_cancel_left]
    congr 1
    field_simp
    ring
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have ht' : 0 < t := by linarith
  exact s.compare ha hα hab (by positivity) (div_lt_self hα ht) (by linarith)

include s in
theorem sharp (ha : aux) : Tri.D ≤ C := by
  let S (j : ℕ) := Ioc (1/cutSize j) (cutSize j)
  have hp (j) : 1 ≤ cutSize j := by unfold cutSize; simp
  have hv (j) := cut_pos j
  have hm : Monotone S := by
    intro i j hij
    have h : cutSize i ≤ cutSize j := by unfold cutSize; gcongr
    exact Ioc_subset_Ioc (one_div_le_one_div_of_le (hv _) h) h
  have he : (⋃ j, S j) = Ioi 0 := by
    ext x
    constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact lt_trans (one_div_pos.mpr (hv j)) hj.1
    intro hx
    have hx' : 0 < x := hx
    obtain ⟨j,hj,hj'⟩ := ((cut_large.eventually (eventually_gt_atTop (1/x))).and
      (cut_large.eventually (eventually_ge_atTop x))).exists
    exact mem_iUnion.mpr ⟨j,(one_div_lt (hv j) hx').mpr hj,hj'⟩
  have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) hm
    (show IntegrableOn (fun v => profile v/v) (⋃ j, S j) by rw [he]; exact profile_int)
  rw [he,profile_integral] at ht
  have hb := le_of_tendsto' (ht.const_mul 4) (fun j => s.interval_le ha (one_div_pos.mpr (hv j))
    (((div_le_one (hv j)).mpr (hp j)).trans (hp j)))
  linarith

end Samples

theorem lower (ha : aux) : Power.Lower Tri.D := by
  intro ε he
  by_contra! h
  choose n hn x u hi hi' herr hsmall using fun j : ℕ =>
    h (j+1) (1/(cutSize j)^2) (by have := cut_pos j; positivity)
  have hl : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans (Nat.le_succ j) (hn j)) tendsto_id
  have hp (j : ℕ) : 0 < (n j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (Nat.zero_lt_succ j) (hn j)
  let s : Samples (Tri.D-ε) := ⟨n,hl,hp,x,u,hi,hi',fun j => (hsmall j).le,herr⟩
  linarith [s.sharp ha]

end GLim.Heat
end
