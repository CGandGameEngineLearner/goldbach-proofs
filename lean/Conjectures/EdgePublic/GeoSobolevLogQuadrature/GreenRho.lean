import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenLog

noncomputable section
namespace GSQ.Green
open Set MeasureTheory Filter Topology Real

lemma contB (R : ℝ) : Continuous (b R) := by
  unfold b
  fun_prop

lemma contRho (R : ℝ) : Continuous (rho R) :=
  by
    unfold rho
    exact (continuous_const (y := (1:ℝ))).div ((continuous_const (y := 4 * Real.pi)).mul ((contB R).pow 4))
      (fun z => mul_ne_zero (by positivity) (pow_ne_zero _ (b_pos R z).ne'))

lemma rho_int {R : ℝ} (hR : 0 < R) : Integrable (rho R) := by
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ)) (r := 4) (by norm_num)
  refine (hi.const_mul ((1 + 4 * R ^ 2) ^ 2 / (4 * Real.pi))).mono'
    (contRho R).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (rho_pos R z).le, show -(4:ℝ) / 2 = -(2:ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_two, rho]
  have hb := b_pos R z
  have h1 : 1 + ‖z‖ ^ 2 ≤ (1 + 4 * R ^ 2) * b R z ^ 2 := by
    rw [b_sq]
    field_simp
    nlinarith only [sq_nonneg ‖z‖,sq_nonneg (R ^ 2)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, ← pow_mul, show (2:ℕ)*2=4 by rfl] at h2
  have hp := Real.pi_pos
  field_simp
  nlinarith only [h2]

lemma bound_of_decay {h : ℂ → ℝ} (hh : Continuous h) (hz : Tendsto h (cocompact ℂ) (𝓝 0)) :
    ∃ C : ℝ, ∀ z, ‖h z‖ ≤ C := by
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp
    (hz (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max C 1,fun z => ?_⟩
  by_cases hk : z ∈ K
  · exact (hC z hk).trans (le_max_left _ _)
  · have h1 : h z ∈ Metric.closedBall (0:ℝ) 1 := hsub hk
    rw [Metric.mem_closedBall,dist_zero_right] at h1
    exact h1.trans (le_max_right _ _)

lemma mul_rho_int {R : ℝ} (hR : 0 < R) {h : ℂ → ℝ} (hh : Continuous h)
    (hz : Tendsto h (cocompact ℂ) (𝓝 0)) : Integrable (fun z => h z * rho R z) := by
  obtain ⟨C,hC⟩ := bound_of_decay hh hz
  refine ((rho_int hR).const_mul C).mono' (hh.mul (contRho R)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (rho_pos R z).le]
  exact mul_le_mul_of_nonneg_right (hC z) (rho_pos R z).le

def bgG (R r : ℝ) : ℝ := R ^ 2 / 2 * Real.log (1 + r ^ 2 / (4 * R ^ 2))
def bgM (R r : ℝ) : ℝ := R ^ 2 * r ^ 2 / (4 * R ^ 2 + r ^ 2)
def bgD (R r : ℝ) : ℝ := 8 * R ^ 4 * r / (4 * R ^ 2 + r ^ 2) ^ 2

lemma bgG_deriv {R r : ℝ} (hR : 0 < R) (hr : 0 < r) : HasDerivAt (bgG R) (bgM R r / r) r := by
  have hl := ((((hasDerivAt_id' r).pow 2).div_const (4 * R ^ 2)).const_add 1).log
    (by dsimp; positivity)
  convert hl.const_mul (R ^ 2 / 2) using 1
  · rfl
  simp only [Pi.pow_apply]
  unfold bgM
  field_simp
  ring

lemma bgM_deriv {R r : ℝ} (hR : 0 < R) : HasDerivAt (bgM R) (bgD R r) r := by
  have h2 := (hasDerivAt_id' r).pow 2
  have hq := (h2.const_mul (R ^ 2)).div (h2.const_add (4 * R ^ 2)) (by dsimp; positivity)
  convert hq using 1
  · rfl
  simp only [Pi.pow_apply]
  unfold bgD
  ring

lemma bgD_cont {R : ℝ} (hR : 0 < R) : Continuous (bgD R) := by
  unfold bgD
  exact (continuous_const.mul continuous_id').div ((continuous_const.add (continuous_id'.pow 2)).pow 2)
    (fun r => by change (4 * R ^ 2 + r ^ 2)^2 ≠ 0; positivity)

lemma bgG_cont (R : ℝ) : Continuous (bgG R) := by
  unfold bgG
  exact continuous_const.mul (Continuous.log (by fun_prop) fun _ => by positivity)

lemma bgG_eq (R : ℝ) (p : ℂ) : bgG R ‖p‖ = R ^ 2 * Real.log (b R p) := by
  unfold bgG
  rw [← b_sq, Real.log_pow]
  push_cast
  ring

lemma bgD_eq {R : ℝ} (hR : 0 < R) (p : ℂ) :
    bgD R ‖p‖ = ‖p‖ * (2 * Real.pi * rho R p) := by
  unfold bgD rho
  rw [show b R p ^ 4 = (b R p ^ 2)^2 by ring, b_sq]
  have hp := Real.pi_pos
  field_simp
  ring

lemma bg_annulus {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) {R : ℝ} (hR : 0 < R)
    {a d : ℝ} (ha : 0 < a) (had : a ≤ d) :
    (∫ z in annulus 0 a d, R ^ 2 * Real.log (b R z) * lap h z - 2 * Real.pi * (h z * rho R z)) =
    (bgG R d * flux h 0 d - bgM R d * avg h 0 d) -
    (bgG R a * flux h 0 a - bgM R a * avg h 0 a) := by
  refine weighted_annulus ha had (fun z _ => ?_) hh (G := bgG R) (M := bgM R) (M' := bgD R)
    (fun _ hr => bgG_deriv hR hr) (fun _ _ => bgM_deriv hR)
    (fun _ _ => (bgD_cont hR).continuousAt) ?_
  · exact (((continuousAt_const.mul ((contB R).continuousAt.log (b_pos R z).ne')).mul
      (lap_cont hh).continuousAt).sub (continuousAt_const.mul
        (hh.continuous.continuousAt.mul (contRho R).continuousAt)))
  · intro r hr θ
    have hn : ‖pt 0 r θ‖ = r := by simpa only [dist_zero_right] using pt_dist 0 hr.le θ
    have h1 := bgG_eq R (pt 0 r θ)
    have h2 := bgD_eq hR (pt 0 r θ)
    rw [hn] at h1 h2
    rw [h1,h2]
    ring

end GSQ.Green
