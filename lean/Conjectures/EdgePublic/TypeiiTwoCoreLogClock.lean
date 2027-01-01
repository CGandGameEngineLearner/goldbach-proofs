import Mathlib

open Set Filter Topology

theorem Conjectures.EdgePublic.TypeiiTwoCoreLogClock : (by
  classical
  exact (∀ (d v : ℝ → ℝ) (c : ℝ), 0 < c →
  (∀ t : ℝ, 1 ≤ t → HasDerivAt d (v t) t) →
  Filter.Tendsto d Filter.atTop Filter.atTop →
  Filter.Tendsto (fun t => v t * Real.exp (d t) * Real.sqrt (d t))
    Filter.atTop (nhds c) →
  Filter.Tendsto (fun t => d t - Real.log t + Real.log (Real.log t) / 2)
    Filter.atTop (nhds (Real.log c)))) := by
  intro d v c hc hd htop hv
  let F := fun t => Real.exp (d t) * Real.sqrt (d t)
  let W := fun t => v t * Real.exp (d t) * Real.sqrt (d t) * (1 + 1 / d t / 2)
  have hpos := htop.eventually (eventually_gt_atTop 0)
  have hD : ∀ᶠ t in atTop, HasDerivAt F (W t) t := by
    filter_upwards [eventually_ge_atTop 1, hpos] with t ht h
    have hp : 0 < d t := h
    have hs := Real.sqrt_pos.2 hp
    have hd' := hd t ht
    convert hd'.exp.mul (hd'.sqrt hp.ne') using 1
    dsimp [W]
    field_simp
    rw [Real.sq_sqrt hp.le]
  have hw : Tendsto W atTop (𝓝 c) := by
    have hl : Tendsto (fun t => 1 / d t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop
    simpa only [zero_div, add_zero, mul_one] using
      hv.mul ((hl.div_const 2).const_add 1)
  have hF : Tendsto (fun t => F t / t) atTop (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hhalf := half_pos hε
    obtain ⟨a, ha⟩ := eventually_atTop.1
      ((eventually_ge_atTop (0:ℝ)).and (hD.and (Metric.tendsto_nhds.mp hw _ hhalf)))
    have ha0 := (ha a le_rfl).1
    have hsmall : Tendsto (fun t : ℝ => (F a - c * a) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop a, Metric.tendsto_nhds.mp hsmall _ hhalf] with t ht htail
    have ht0 := ha0.trans_lt ht
    obtain ⟨u, hu, hs⟩ := exists_hasDerivAt_eq_slope F W ht
      (fun x hx => (ha x hx.1).2.1.continuousAt.continuousWithinAt)
      (fun x hx => (ha x hx.1.le).2.1)
    have hw' := (ha u hu.1.le).2.2
    rw [Real.dist_eq, abs_lt] at hw'
    rw [Real.dist_eq, sub_zero, abs_lt, lt_div_iff₀ ht0, div_lt_iff₀ ht0] at htail
    have he := (eq_div_iff (sub_pos.mpr ht).ne').mp hs
    rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      lt_div_iff₀ ht0, div_lt_iff₀ ht0]
    constructor
    · nlinarith [mul_lt_mul_of_pos_right hw'.1 (sub_pos.mpr ht)]
    · nlinarith [mul_lt_mul_of_pos_right hw'.2 (sub_pos.mpr ht)]
  let L := fun t => d t + Real.log (d t) / 2 - Real.log t
  have hL : Tendsto L atTop (𝓝 (Real.log c)) := by
    apply (hF.log hc.ne').congr'
    filter_upwards [hpos, eventually_gt_atTop 0] with t ht ht0
    have h : 0 < d t := ht
    dsimp [F, L]
    rw [Real.log_div (by positivity) ht0.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_sqrt h.le]
  have hld : Tendsto (fun t => Real.log (d t) / d t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp htop
  have hratio : Tendsto (fun t => Real.log t / d t) atTop (𝓝 1) := by
    have hh := ((hld.div_const 2).const_add 1).sub (hL.div_atTop htop)
    rw [zero_div, add_zero, sub_zero] at hh
    apply hh.congr'
    filter_upwards [hpos] with t ht
    have h : 0 < d t := ht
    dsimp [L]
    field_simp
    ring
  have hfin := hL.add ((hratio.log one_ne_zero).div_const 2)
  rw [Real.log_one, zero_div, add_zero] at hfin
  apply hfin.congr'
  filter_upwards [hpos, eventually_gt_atTop 1] with t ht ht1
  have h : 0 < d t := ht
  dsimp [L]
  rw [Real.log_div (Real.log_pos ht1).ne' h.ne']
  ring
