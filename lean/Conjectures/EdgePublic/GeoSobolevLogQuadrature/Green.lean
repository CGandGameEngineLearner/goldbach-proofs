import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenRho

noncomputable section
namespace GSQ
open Set MeasureTheory Filter Topology Real Green

lemma green_bg_int (R : ℝ) {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h)
    (hl : HasCompactSupport (lap h)) :
    Integrable (fun z : ℂ => R ^ 2 * Real.log (b R z) * lap h z) := by
  have hc : Continuous (fun z => R ^ 2 * Real.log (b R z)) :=
    continuous_const.mul ((contB R).log fun z => (b_pos R z).ne')
  exact hc.locallyIntegrable.integrable_smul_right_of_hasCompactSupport (lap_cont hh) hl

lemma green_bg {R : ℝ} (hR : 0 < R) {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h)
    (hz : Tendsto h (cocompact ℂ) (𝓝 0)) (hl : HasCompactSupport (lap h)) :
    (∫ z : ℂ, R ^ 2 * Real.log (b R z) * lap h z) =
      2 * Real.pi * ∫ z : ℂ, h z * rho R z := by
  have hf := green_bg_int R hh hl
  have hg := (mul_rho_int hR hh.continuous hz).const_mul (2 * Real.pi)
  have hm : Continuous (bgM R) := continuous_iff_continuousAt.mpr fun _ =>
    (bgM_deriv hR).continuousAt
  have hb : Continuous (fun t => bgM R t * avg h 0 t - bgG R t * flux h 0 t) :=
    (hm.mul (avg_cont hh.continuous 0)).sub ((bgG_cont R).mul (flux_cont hh 0))
  rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub hf hg]
  refine (annulus_ae 0).integral_eq_of_tendsto _ (hf.sub hg) ?_
  have h0 : bgM R 0 = 0 := by simp [bgM]
  have hu : Tendsto (fun r : ℝ =>
      bgM R r⁻¹ * avg h 0 r⁻¹ - bgG R r⁻¹ * flux h 0 r⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,h0,flux_zero,mul_zero,zero_mul,sub_zero] using
      (hb.continuousAt.tendsto.comp tendsto_inv_atTop_zero)
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),flux_tail hh hl hz 0] with r hr htail
  rw [bg_annulus hh hR (inv_ann hr).1 (inv_ann hr).2,htail.1,htail.2]
  ring

lemma green_pot_int {n : ℕ} (x : Fin n → ℂ) (R C : ℝ) {H : ℂ → ℝ} (hh : ContDiff ℝ 2 H)
    (hl : HasCompactSupport (lap H)) :
    Integrable (fun p : ℂ => pot x R C p * lap H p) := by
  have hc : Continuous (fun z => (n:ℝ) * Real.log (b R z)) :=
    continuous_const.mul ((contB R).log fun z => (b_pos R z).ne')
  have hg : Integrable (fun z => (n:ℝ) * Real.log (b R z) * lap H z) :=
    hc.locallyIntegrable.integrable_smul_right_of_hasCompactSupport (lap_cont hh) hl
  have hf := integrable_finsetSum (s := Finset.univ) (fun i _ => green_log_integrable hh hl (x i))
  simp only [pot, add_mul, sub_mul, Finset.sum_mul]
  exact (hf.sub hg).add (((lap_cont hh).integrable_of_hasCompactSupport hl).const_mul C)

theorem green_pot {n : ℕ} (x : Fin n → ℂ) {R : ℝ} (hR : 0 < R) (hn : (n:ℝ) = R^2)
    (C : ℝ) {H : ℂ → ℝ} (hh : ContDiff ℝ 2 H)
    (hzero : Tendsto H (cocompact ℂ) (𝓝 0)) (hlap : HasCompactSupport (lap H)) :
    (∫ p : ℂ, pot x R C p * lap H p) = 2 * Real.pi * nu x R H := by
  have hf := integrable_finsetSum (s := Finset.univ) (fun i _ => green_log_integrable hh hlap (x i))
  have hg := green_bg_int R hh hlap
  have hk := ((lap_cont hh).integrable_of_hasCompactSupport hlap (μ := volume)).const_mul C
  simp only [pot, hn, add_mul, sub_mul, Finset.sum_mul]
  rw [integral_add (by exact hf.sub hg) hk, integral_sub hf hg,
    integral_finsetSum _ (fun i _ => green_log_integrable hh hlap (x i)),
    integral_const_mul, green_zero hh hzero hlap, green_bg hR hh hzero hlap]
  simp only [green_log hh hzero hlap, nu, Finset.mul_sum, mul_sub, mul_zero, add_zero]

end GSQ
