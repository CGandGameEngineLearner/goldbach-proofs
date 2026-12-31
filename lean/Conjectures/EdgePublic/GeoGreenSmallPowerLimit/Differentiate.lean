import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenNorm

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology

variable {f : Y → ℝ} {k d : ℝ → ℝ → ℝ} {a : ℝ}

lemma op_joint (hf : Integrable f μ) (hk : Continuous (Function.uncurry k)) :
    Continuous (fun p : ℝ × Y => operator (k p.1) f p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨S,hs,hp⟩ := exists_compact_mem_nhds p.1
  obtain ⟨M,hM⟩ := (hs.prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).exists_bound_of_continuousOn
    hk.continuousOn
  refine continuousAt_of_dominated (F := fun (q : ℝ × Y) y => f y * k q.1 (dot q.2 y))
    (.of_forall fun q => (operator_mul_int (k := k q.1)
      (hk.comp (continuous_const.prodMk continuous_id)) q.2 hf).aestronglyMeasurable)
    ?_ (hf.norm.mul_const M) (.of_forall fun y => ?_)
  · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hp] with q hq
    refine .of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM (q.1,dot q.2 y) ⟨hq,dot_range _ _⟩) (norm_nonneg _)
  · exact (continuous_const.mul (hk.comp (continuous_fst.prodMk
      (show Continuous (fun q : ℝ × Y => dot q.2 y) by unfold dot; fun_prop)))).continuousAt

private lemma op_deriv (hf : Integrable f μ)
    (hk : Continuous (Function.uncurry k)) (hd : Continuous (Function.uncurry d))
    (hkd : ∀ t > 0, ∀ z, HasDerivAt (fun a => k a z) (d t z/t) t)
    (ha : 0 < a) (w : Y) :
    HasDerivAt (fun t => operator (k t) f w) (operator (d a) f w / a) a := by
  let S := Icc (a/2) (2*a)
  have hs : S ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hp (x : ℝ) (hx : x ∈ S) : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have hc : ContinuousOn (fun p : ℝ × ℝ => d p.1 p.2 / p.1) (S ×ˢ Icc (-1:ℝ) 1) :=
    hd.continuousOn.div continuousOn_fst fun p h => (hp _ h.1).ne'
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hi (t : ℝ) : Integrable (fun y => f y * k t (dot w y)) μ :=
    operator_mul_int (k := k t) (hk.comp (continuous_const.prodMk continuous_id)) w hf
  have hj : Integrable (fun y => f y * d a (dot w y)) μ :=
    operator_mul_int (k := d a) (hd.comp (continuous_const.prodMk continuous_id)) w hf
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => f y * k t (dot w y)) (F' := fun t y => f y * d t (dot w y) / t)
    hs (.of_forall fun t => (hi t).aestronglyMeasurable) (hi a)
    (hj.div_const a).aestronglyMeasurable
    (.of_forall fun y x hx => by
      rw [mul_div_assoc,norm_mul]
      exact mul_le_mul_of_nonneg_left (hM (x,dot w y) ⟨hx,dot_range _ _⟩) (norm_nonneg _))
    (hf.norm.mul_const M) (.of_forall fun y x hx => by
      rw [mul_div_assoc]
      exact (hkd x (hp _ hx) (dot w y)).const_mul _)
  unfold operator
  rw [← integral_div]
  exact h.2

lemma pairing_joint {l : ℝ → ℝ → ℝ} (hf : Integrable f μ)
    (hk : Continuous (Function.uncurry k)) (hl : Continuous (Function.uncurry l)) :
    Continuous (fun a => pairing (k a) (l a) f) := by
  simpa only [setIntegral_univ,pairing] using continuous_parametric_integral_of_continuous
    (μ := μ) (f := fun a w => operator (k a) f w * operator (l a) f w)
      ((op_joint hf hk).mul (op_joint hf hl)) isCompact_univ

lemma paired_deriv {l r : ℝ → ℝ → ℝ} (hf : Integrable f μ)
    (hk : Continuous (Function.uncurry k)) (hd : Continuous (Function.uncurry d))
    (hl : Continuous (Function.uncurry l)) (hr : Continuous (Function.uncurry r))
    (hkd : ∀ t > 0, ∀ z, HasDerivAt (fun a => k a z) (d t z/t) t)
    (hlr : ∀ t > 0, ∀ z, HasDerivAt (fun a => l a z) (r t z/t) t)
    (ha : 0 < a) :
    HasDerivAt (fun t => pairing (k t) (l t) f)
      ((pairing (d a) (l a) f + pairing (k a) (r a) f) / a) a := by
  let S := Icc (a/2) (2*a)
  have hs : S ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
  have hp (x : ℝ) (hx : x ∈ S) : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  let G := fun t w => operator (k t) f w * operator (l t) f w
  let D := fun t w => (operator (d t) f w * operator (l t) f w +
      operator (k t) f w * operator (r t) f w) / t
  have hc : ContinuousOn (Function.uncurry D) (S ×ˢ (univ : Set Y)) :=
    (((op_joint hf hd).mul (op_joint hf hl)).add
      ((op_joint hf hk).mul (op_joint hf hr))).continuousOn.div continuousOn_fst
        fun p h => (hp _ h.1).ne'
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  have hi (t : ℝ) : Integrable (G t) μ := ci
    (((op_joint hf hk).mul (op_joint hf hl)).comp
      ((continuous_const (y := t)).prodMk continuous_id))
  have hy {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u)) :
      Continuous (operator (u a) f) :=
    (op_joint hf hu).comp ((continuous_const (y := a)).prodMk continuous_id)
  have hd₁ : Integrable (fun w => operator (d a) f w * operator (l a) f w) μ := ci ((hy hd).mul (hy hl))
  have hd₂ : Integrable (fun w => operator (k a) f w * operator (r a) f w) μ := ci ((hy hk).mul (hy hr))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := D)
    hs (.of_forall fun t => (hi t).aestronglyMeasurable) (hi a)
    (((hd₁.add hd₂).div_const a).aestronglyMeasurable)
    (.of_forall fun w x hx => hM (x,w) ⟨hx,mem_univ _⟩)
    (integrable_const M) (.of_forall fun w x hx => by
      have hx' := hp _ hx
      convert (op_deriv hf hk hd hkd hx' w).mul (op_deriv hf hl hr hlr hx' w) using 1
      unfold D
      ring)
  unfold pairing
  rw [← integral_add hd₁ hd₂,← integral_div]
  exact h.2

end GLim.Heat
end
