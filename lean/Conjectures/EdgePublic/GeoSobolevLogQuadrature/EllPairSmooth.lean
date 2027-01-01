import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSupport

noncomputable section
namespace GSQ
open MeasureTheory Set
open scoped ContDiff Topology

lemma ellFar_smooth {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (T : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => ellFar η W T f x.1 x.2 id)
      {x | 5*W < ‖x.2-x.1‖} := by
  let U := {x : ℂ × ℂ | 5*W < ‖x.2-x.1‖}
  let G := fun (x : ℂ × ℂ) (v : ℂ) =>
    ellEval η (x.1/T) (W/T) f v * (ellG v * ellTail η W (x.2-x.1) v)
  have hU : IsOpen U := isOpen_lt continuous_const ((continuous_snd.sub continuous_fst).norm)
  have hG : ContDiffOn ℝ ∞ G.uncurry (U ×ˢ ellBall) := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    have hx' : 5*W < ‖x.2-x.1‖ := hx
    have hx0 : x.2-x.1 ≠ 0 := norm_pos_iff.mp (by linarith)
    let V := (ℂ × ℂ) × ℂ
    have hd : ContDiff ℝ ∞ (fun t : V => t.1.2 - t.1.1) := by fun_prop
    have hk : ContDiff ℝ ∞ (fun t : V => ellKick η t.2) :=
      (ellA η).toContinuousLinearMap.contDiff.comp (contDiff_const.mul contDiff_snd)
    have hz : ContDiff ℝ ∞ (fun t : V => (t.1.2 - t.1.1) - W * ellKick η t.2) :=
      hd.sub (contDiff_const.mul hk)
    have hv0 := ellTail_ne he hW hx'.le hv
    have ht : ContDiffAt ℝ ∞ (fun t : V => ellTail η W (t.1.2-t.1.1) t.2) (x,v) :=
      ((hd.contDiffAt.norm ℝ hx0).log (norm_ne_zero_iff.mpr hx0)).sub
        ((hz.contDiffAt.norm ℝ hv0).log (norm_ne_zero_iff.mpr hv0))
    have hp : ContDiff ℝ ∞ (fun t : V => t.1.1 / T) :=
      (contDiff_fst.comp contDiff_fst).div_const _
    have hm : ContDiff ℝ ∞ (fun t : V => ellEval η (t.1.1/T) (W/T) f t.2) :=
      hf.comp (hp.add (contDiff_const.mul
        ((ellA η).toContinuousLinearMap.contDiff.comp contDiff_snd)))
    exact (hm.contDiffAt.mul ((ellG_smooth.comp contDiff_snd).contDiffAt.mul ht)).contDiffWithinAt
  exact hG.parametric_integral hU ellBall_compact (Subset.refl _)
    (μ := volume) ellBall_compact.measure_ne_top

lemma ellPair_smooth {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (T : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    {p q : ℂ} (hp : p ≠ q) :
    ContDiffAt ℝ ∞ (Function.uncurry (ellPair η W T f)) (p,q) := by
  have hc : Continuous (fun x : ℂ × ℂ => ‖x.2-x.1‖) :=
    (continuous_snd.sub continuous_fst).norm
  by_cases h : 5*W < ‖q-p‖
  · have hU : {x : ℂ × ℂ | 5*W < ‖x.2-x.1‖} ∈ 𝓝 (p,q) :=
      (isOpen_lt continuous_const hc).mem_nhds h
    have hd := (ellFar_smooth he hW T hf).contDiffAt hU
    apply ((contDiffAt_const (c := (2 : ℝ))).mul hd).congr_of_eventuallyEq
    filter_upwards [hU] with x hx
    exact ellPair_far he hW (le_of_lt hx) T hf.continuous
  · let U := {x : ℂ × ℂ | 0 < ‖x.2-x.1‖}
    have hU : IsOpen U := isOpen_lt continuous_const hc
    have h0 : (p,q) ∈ U := norm_pos_iff.mpr (sub_ne_zero.mpr hp.symm)
    have h1 : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => x.2-x.1) U := by fun_prop
    have h2 : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => x.1/T) U :=
      (contDiff_fst.div_const _).contDiffOn
    have hd := ellNear_on hU (contDiffOn_const (c := η)) h1 h2
      (contDiffOn_const (c := W/T)) (1/W) (fun _ _ => by linarith)
      (fun _ hz => norm_pos_iff.mp hz) (f := fun _ => f)
      (fun _ _ _ => (hf.comp contDiff_snd).contDiffAt)
    have h3 : {x : ℂ × ℂ | ‖x.2-x.1‖ < 10*W} ∈ 𝓝 (p,q) :=
      (isOpen_lt hc continuous_const).mem_nhds (show ‖q-p‖ < 10*W by linarith)
    apply (hd.contDiffAt (hU.mem_nhds h0)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds h0, h3] with x hx hx'
    exact ellPair_near_chart he hW (sub_ne_zero.mp (norm_pos_iff.mp hx)).symm
      (le_of_lt hx') T hf.continuous

end GSQ
