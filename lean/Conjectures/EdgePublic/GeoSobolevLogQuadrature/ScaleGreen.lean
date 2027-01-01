import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ScaleTail

noncomputable section
namespace GSQ.EllScale
open MeasureTheory Metric Filter Topology
open scoped ContDiff

variable {L s W T : ℝ} {ξ p q : ℂ} {f : ℂ → ℝ}

lemma cut_row_zero (h : Ok L s W T ξ) (hf : ContDiff ℝ ∞ f) (p : ℂ) :
    Tendsto (ellCutErr s ξ W T f p) (cocompact ℂ) (𝓝 0) := by
  have hd := (far_zero h.eta h.wp T p hf).const_mul (2 : ℝ)
  rw [mul_zero] at hd
  apply hd.congr'
  filter_upwards [(sub_escape p).eventually (eventually_ge_atTop (5*W))] with q hq
  exact (err_far h hf.continuous hq).symm

lemma cut_lap_far (h : Ok L s W T ξ) (hf : ContDiff ℝ ∞ f) (hq : 5*W < ‖q-p‖) :
    lapY (ellCutErr s ξ W T f) p q = 0 := by
  have hn : {z : ℂ | 5*W < ‖z-p‖} ∈ 𝓝 q :=
    (isOpen_lt continuous_const ((continuous_id'.sub continuous_const).norm)).mem_nhds hq
  have he : ellCutErr s ξ W T f p =ᶠ[𝓝 q]
      (fun z : ℂ => 2 * ellFar (s*ξ) W T f p z id) := by
    filter_upwards [hn] with z hz
    exact err_far h hf.continuous (le_of_lt hz)
  have hu : {z : ℂ × ℂ | 5*W < ‖z.2-z.1‖} ∈ 𝓝 (p,q) :=
    (isOpen_lt continuous_const ((continuous_snd.sub continuous_fst).norm)).mem_nhds hq
  have hc := (ellFar_smooth h.eta h.wp T hf).contDiffAt hu
  have hd : ContDiffAt ℝ 2 (fun z => ellFar (s*ξ) W T f p z id) q :=
    (hc.comp q (f := fun z => (p,z)) (by fun_prop)).of_le (by simp)
  rw [lapY, Green.lap_congr he, Green.lap_mul 2 q hd, far_lap h.eta h.wp hq T hf, mul_zero]

lemma cut_lap_out (h : Ok L s W T ξ) (hsup : ∀ u, 4 < ‖u‖ → f u = 0)
    (hp : 7*T ≤ ‖p‖) (q : ℂ) : lapY (ellCutErr s ξ W T f) p q = 0 := by
  have hh : ellCutErr s ξ W T f p = fun _ => 0 := funext (cut_out h hsup hp)
  rw [lapY, hh]
  simp [lap]

lemma scale_green (h : Ok L s W T ξ) (hf : ContDiff ℝ ∞ f)
    (hsup : ∀ u, 4 < ‖u‖ → f u = 0) : GreenPairData (ellCutErr s ξ W T f) 0 (128*T) := by
  refine GreenPairData.of_first (cut_smooth h hf) (cut_row_zero h hf) ?_ ?_
  · intro p q hq
    by_cases hp : 7*T ≤ ‖p‖
    · exact cut_lap_out h hsup hp q
    refine cut_lap_far h hf ?_
    rw [mem_ball_zero_iff, not_lt] at hq
    linarith [h.wt, h.tp, norm_sub_norm_le q p]
  · intro p hp
    rw [mem_ball_zero_iff, not_lt] at hp
    exact cut_local h hsup (by linarith [h.tp])

private lemma lap_zero_of_vanish {H : ℂ → ℂ → ℝ} (hz : ∀ᶠ z : ℂ × ℂ in 𝓝 (p,q),
    H z.1 z.2 = 0) : lapPair H p q = 0 := by
  rw [Green.lapPair_congr (K := fun _ _ => 0) hz]
  simp [lapPair, lapY, lap]

lemma cut_pair_micro (s : ℝ) (ξ : ℂ) (W T : ℝ) (f : ℂ → ℝ) (hr : ‖q-p‖ < 1) :
    lapPair (ellCutErr s ξ W T f) p q = 0 :=
  lap_zero_of_vanish (cut_micro s ξ W T f hr)

lemma cut_pair_out (h : Ok L s W T ξ) (hsup : ∀ u, 4 < ‖u‖ → f u = 0)
    (hp : 8*T ≤ ‖p‖) (q : ℂ) : lapPair (ellCutErr s ξ W T f) p q = 0 := by
  apply lap_zero_of_vanish
  filter_upwards [(continuousAt_fst (p := (p,q))).eventually (cut_local h hsup hp)]
    with z hz
  exact hz _

lemma cut_pair_far (h : Ok L s W T ξ) (hf : ContDiff ℝ ∞ f)
    (hq : 5*W < ‖q-p‖) : lapPair (ellCutErr s ξ W T f) p q = 0 := by
  have hu : {z : ℂ | 5*W < ‖q-z‖} ∈ 𝓝 p :=
    (isOpen_lt continuous_const ((continuous_const.sub continuous_id').norm)).mem_nhds hq
  have he : (fun z => lapY (ellCutErr s ξ W T f) z q) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hu] with z hz
    exact cut_lap_far h hf hz
  rw [lapPair, Green.lap_congr he]
  simp [lap]

end GSQ.EllScale
