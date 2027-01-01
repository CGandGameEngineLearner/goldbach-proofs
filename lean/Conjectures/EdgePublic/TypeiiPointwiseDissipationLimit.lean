import Mathlib

open Set Filter

theorem Conjectures.EdgePublic.TypeiiPointwiseDissipationLimit : (by
  classical
  exact (∀ (J v P e : ℝ → ℝ) (c L : ℝ), 0 < c →
  Filter.Tendsto P Filter.atTop (nhds L) →
  Filter.Tendsto e Filter.atTop (nhds 0) →
  (∀ t : ℝ, 1 ≤ t → 0 ≤ P t ∧ P t ≤ J t ∧ HasDerivAt J (v t) t ∧
    v t ≤ -(2 * c - 2 / t) * J t + (2 * c + 2 * e t) * P t) →
  Filter.Tendsto J Filter.atTop (nhds L))) := by
  intro J v P e c L hc hP he h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 1, hP.eventually (lt_mem_nhds ha)] with t ht hp
    exact lt_of_lt_of_le hp (h t ht).2.1
  intro b hb
  obtain ⟨m, hm, hmb⟩ := exists_between hb
  have h2 : Tendsto (fun t : ℝ => 2/t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hf : Tendsto (fun t => (2*c + 2*e t) * P t - (2*c - 2/t) * m) atTop
      (nhds ((2*c + 2*0) * L - (2*c - 0) * m)) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul he)).mul hP).sub
      ((tendsto_const_nhds.sub h2).mul tendsto_const_nhds)
  have hn : (2*c + 2*0) * L - (2*c - 0) * m < 0 := by
    simpa using sub_neg.mpr (mul_lt_mul_of_pos_left hm (show 0 < 2*c by positivity))
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1 : ℝ)).and (hf.eventually (gt_mem_nhds hn)))
  let q := fun t : ℝ => Real.exp (2*c*t) / (2*c*t)^2
  have dq (t : ℝ) (ht : T ≤ t) : HasDerivAt q ((2*c - 2/t) * q t) t := by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hT t ht).1
    have hct := hasDerivAt_const_mul (x := t) (2*c)
    convert hct.exp.fun_div (hct.fun_pow 2) (by positivity) using 1
    dsimp [q]
    norm_num
    field_simp
  let g := fun t => q t * (J t - m)
  have dg (t : ℝ) (ht : T ≤ t) : HasDerivAt g
      ((2*c - 2/t) * q t * (J t - m) + q t * v t) t :=
    (dq t ht).fun_mul ((h t (hT t ht).1).2.2.1.sub_const m)
  have ag : StrictAntiOn g (Ici T) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici T)
      (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' : T ≤ t := interior_subset ht
    obtain ⟨ht1, hforce⟩ := hT t ht'
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hq : 0 < q t := by unfold q; positivity
    rw [(dg t ht').deriv]
    have hneg : (2*c - 2/t) * (J t - m) + v t < 0 := by
      linarith only [hforce, (h t ht1).2.2.2]
    linarith only [mul_neg_of_pos_of_neg hq hneg]
  have hqtop : Tendsto q atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 2).comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [eventually_gt_atTop T,
    (hqtop.atTop_mul_const (sub_pos.mpr hmb)).eventually (eventually_gt_atTop (g T))]
      with t ht hbig
  have hs : q t * (J t - m) < q t * (b - m) :=
    (ag (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht).trans hbig
  have hq : 0 ≤ q t := by unfold q; positivity
  exact (sub_lt_sub_iff_right m).mp (lt_of_mul_lt_mul_left hs hq)
