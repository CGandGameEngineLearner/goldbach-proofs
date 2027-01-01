import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Basic

noncomputable section
namespace GSQ
open MeasureTheory Real

lemma lap_cont {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) : Continuous (lap h) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hc (u : ℂ) : Continuous (fun z => fderiv ℝ (fun w => fderiv ℝ h w u) z u) := by
    have hcu : ContDiff ℝ 1 (fun w => fderiv ℝ h w u) := hd.clm_apply contDiff_const
    exact (hcu.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hc 1).add (hc Complex.I)

namespace Green

def e (θ : ℝ) : ℂ := Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I
def j (θ : ℝ) : ℂ := -Real.sin θ • (1 : ℂ) + Real.cos θ • Complex.I
def pt (c : ℂ) (r θ : ℝ) := c + r • e θ

lemma e_norm (θ : ℝ) : ‖e θ‖ = 1 := by
  have he : e θ = Complex.exp (θ * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp [e, Complex.real_smul]
  rw [he, Complex.norm_exp_ofReal_mul_I]

lemma pt_dist (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    dist (pt c r θ) c = r := by
  simp [pt, dist_eq_norm, e_norm, abs_of_nonneg hr]

lemma pt_eq_polar (c : ℂ) (r θ : ℝ) :
    pt c r θ = c + Complex.polarCoord.symm (r, θ) := by
  simp [pt, e, Complex.polarCoord_symm_apply, Complex.real_smul, mul_add]

lemma e_deriv (θ : ℝ) : HasDerivAt e (j θ) θ :=
  ((Real.hasDerivAt_cos θ).smul_const (1 : ℂ)).add ((Real.hasDerivAt_sin θ).smul_const Complex.I)

lemma j_deriv (θ : ℝ) : HasDerivAt j (-(e θ)) θ := by
  rw [e, neg_add, ← neg_smul, ← neg_smul]
  exact
    (((Real.hasDerivAt_sin θ).neg.smul_const (1 : ℂ)).add
      ((Real.hasDerivAt_cos θ).smul_const Complex.I))

lemma pt_cont (c : ℂ) : ContDiff ℝ 1 (fun p : ℝ × ℝ => pt c p.1 p.2) := by
  unfold pt e
  fun_prop

lemma pt_rad (c : ℂ) (r θ : ℝ) : HasDerivAt (fun s => pt c s θ) (e θ) r := by
  have h := ((hasDerivAt_id' r).smul_const (e θ)).const_add c
  rw [one_smul] at h
  exact h

lemma pt_ang (c : ℂ) (r θ : ℝ) : HasDerivAt (pt c r) (r • j θ) θ :=
  ((e_deriv θ).const_smul r).const_add c

def grad (h : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ := fderiv ℝ h z
def hes (h : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fderiv ℝ (grad h) z

lemma grad_diff {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) : ContDiff ℝ 1 (grad h) :=
  hh.fderiv_right (by norm_num)

lemma hes_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θ : ℝ) :
    B (e θ) (e θ) + B (j θ) (j θ) = B 1 1 + B Complex.I Complex.I := by
  simp only [e, j, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  linear_combination (B 1 1 + B Complex.I Complex.I) * Real.sin_sq_add_cos_sq θ

lemma hes_lap {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) (z : ℂ) (θ : ℝ) :
    hes h z (e θ) (e θ) + hes h z (j θ) (j θ) = lap h z := by
  rw [hes_trace]
  have hd := (grad_diff hh).differentiable (by simp) z
  have he (u : ℂ) : fderiv ℝ (fun w => fderiv ℝ h w u) z u = hes h z u u := by
    change fderiv ℝ (fun w => grad h w u) z u = _
    simp [fderiv_clm_apply hd (differentiableAt_const u), hes]
  exact congrArg₂ (· + ·) (he 1).symm (he Complex.I).symm

end Green
end GSQ
