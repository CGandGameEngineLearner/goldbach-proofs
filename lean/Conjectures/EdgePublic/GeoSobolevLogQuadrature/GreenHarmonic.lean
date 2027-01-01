import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenLocal

noncomputable section
namespace GSQ
open Set MeasureTheory Filter Topology Metric Real

lemma Green.logdiff {D : ℝ} (hD : 0 < D) {z p c : ℂ}
    (hz : z ∈ ball c D) (hp : p ∉ ball c (2 * D)) :
    ‖Real.log ‖z - p‖ - Real.log ‖c - p‖‖ ≤ Real.log 2 := by
  rw [mem_ball, dist_eq_norm] at hz
  rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at hp
  have h1 : ‖z - p‖ ≤ ‖z - c‖ + ‖c - p‖ := by simpa only [dist_eq_norm] using dist_triangle z c p
  have h2 : ‖c - p‖ ≤ ‖z - c‖ + ‖z - p‖ := by
    rw [norm_sub_rev z c]; simpa only [dist_eq_norm] using dist_triangle c z p
  have hc : 0 < ‖c-p‖ := by linarith
  have hzp : 0 < ‖z-p‖ := by linarith
  have h3 := Real.log_le_log hc (show ‖c-p‖ ≤ 2 * ‖z-p‖ by linarith)
  have h4 := Real.log_le_log hzp (show ‖z-p‖ ≤ 2 * ‖c-p‖ by linarith)
  rw [Real.log_mul (by norm_num) hzp.ne'] at h3
  rw [Real.log_mul (by norm_num) hc.ne'] at h4
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

lemma Green.harmonic_tail {h : ℂ → ℝ} {p c : ℂ} {B D : ℝ}
    (hD : 0 < D) (hp : p ∉ ball c (2*D)) (hh : ContDiff ℝ 2 h)
    (hz : Tendsto h (cocompact ℂ) (𝓝 0)) (hl : ∀ z, z ∉ ball c D → lap h z = 0)
    (hb : ∀ z ∈ ball c D, ‖lap h z‖ ≤ B) :
    ‖h p‖ ≤ (Real.log 2 * B * volume.real (ball c D)) / (2 * Real.pi) := by
  have hk := support_of_ball hl
  let f := fun z : ℂ => (Real.log ‖z-p‖ - Real.log ‖c-p‖) * lap h z
  have he : (∫ z in ball c D, f z) = 2 * Real.pi * h p := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hZ => by simp [f,hl z hZ])]
    simp only [f, sub_mul]
    rw [integral_sub (green_log_integrable hh hk p)
      (((lap_cont hh).integrable_of_hasCompactSupport hk).const_mul _),
      green_log hh hz hk,integral_const_mul,green_zero hh hz hk,mul_zero,sub_zero]
  have hu := norm_setIntegral_le_of_norm_le_const (f := f) (μ := volume)
    (show volume (ball c D) < ⊤ from measure_ball_lt_top) (C := Real.log 2 * B) (fun z hZ => by
      unfold f; rw [norm_mul]
      exact mul_le_mul (logdiff hD hZ hp) (hb z hZ) (norm_nonneg _) (Real.log_nonneg (by norm_num)))
  rw [he,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),mul_comm] at hu
  exact (le_div_iff₀ (by positivity)).mpr hu

theorem GreenPairData.of_harmonic {H : ℂ → ℂ → ℝ} {c : ℂ} {D : ℝ}
    (hD : 0 < D) (hh : ContDiff ℝ 4 (Function.uncurry H))
    (hr : ∀ p, Tendsto (H p) (cocompact ℂ) (𝓝 0))
    (hrc : ∀ p q, q ∉ ball c D → lapY H p q = 0)
    (hc : ∀ q, Tendsto (fun p => lapY H p q) (cocompact ℂ) (𝓝 0))
    (hcc : ∀ p q, p ∉ ball c D → lapPair H p q = 0) :
    GreenPairData H c D := by
  refine of_smooth hh hr hrc hc hcc ?_
  have hy := Green.lapY_smooth hh
  have hL : Continuous (Function.uncurry (lapPair H)) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨p,q⟩
    have hu : ContDiffAt ℝ (0+1+1)
        (Function.uncurry (fun y x => lapY H x y)) (q,p) := by
      exact (hy.of_le (by norm_num : (0+1+1 : WithTop ℕ∞) ≤ 2)).contDiffAt.comp
        (f := fun z : ℂ × ℂ => (z.2,z.1)) (q,p) (by fun_prop)
    exact (Green.param_lap (m := 0) (F := fun y x => lapY H x y) hu).continuousAt.comp
      (f := fun z : ℂ × ℂ => (z.2,z.1)) (x := (p,q)) (by fun_prop)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall c D).prod (isCompact_closedBall c D)).exists_bound_of_continuousOn
    hL.continuousOn
  obtain ⟨A,hA⟩ := ((isCompact_closedBall c (2*D)).prod (isCompact_closedBall c D)).exists_bound_of_continuousOn
    hy.continuous.continuousOn
  refine ⟨max (max A 0) (Real.log 2 * B * volume.real (ball c D) / (2 * Real.pi)),fun p q => ?_⟩
  by_cases hq : q ∈ ball c D
  · by_cases hp : p ∈ ball c (2*D)
    · exact le_max_of_le_left (le_max_of_le_left
        (hA (p,q) ⟨ball_subset_closedBall hp,ball_subset_closedBall hq⟩))
    have hd : ContDiff ℝ 2 (fun x => lapY H x q) := hy.comp (f := fun x => (x,q)) (by fun_prop)
    exact le_max_of_le_right (Green.harmonic_tail (p := p) (h := fun z => lapY H z q) hD hp hd (hc q)
      (fun z hz => hcc z q hz) (fun z hz => hB (z,q)
        ⟨ball_subset_closedBall hz,ball_subset_closedBall hq⟩))
  rw [hrc p q hq,norm_zero]
  exact le_max_of_le_left (le_max_right _ _)

end GSQ
