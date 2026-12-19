module

public import EHP.UniformExteriorRays
public import EHP.CriticalValueScaling

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric
open scoped Topology

namespace EHP

def rotatedExteriorInverse (f : ℂ → ℂ) (v w : ℂ) : ℂ := v⁻¹*f (v*w)

theorem rotatedExteriorInverse_analytic (f : ℂ → ℂ) (v w : ℂ)
    (hf : AnalyticAt ℂ f (v*w)) : AnalyticAt ℂ (rotatedExteriorInverse f v) w := by
  exact analyticAt_const.mul (hf.comp (analyticAt_const.mul analyticAt_id))

theorem rotatedExteriorInverse_derivative (f : ℂ → ℂ) (v w : ℂ) (hv : v≠0)
    (hf : AnalyticAt ℂ f (v*w)) : deriv (rotatedExteriorInverse f v) w=deriv f (v*w) := by
  have h := (hf.hasStrictDerivAt.hasDerivAt.comp w ((hasDerivAt_id w).const_mul v)).const_mul v⁻¹
  have he : v⁻¹*(deriv f (v*w)*(v*1))=deriv f (v*w) := by field_simp
  simpa only [rotatedExteriorInverse,he,Function.comp_def] using! h.deriv

theorem rotatedExteriorInverse_injective (f : ℂ → ℂ) (v : ℂ) (hv : ‖v‖=1)
    (R : ℝ) (hf : InjOn f {w | R ≤ ‖w‖}) :
    InjOn (rotatedExteriorInverse f v) {w | R ≤ ‖w‖} := by
  have hv0 : v≠0 := by intro h; simp [h] at hv
  intro w hw z hz he
  change R ≤ ‖w‖ at hw
  change R ≤ ‖z‖ at hz
  apply mul_left_cancel₀ hv0
  apply hf
  · change R ≤ ‖v*w‖
    simpa only [norm_mul,hv,one_mul] using hw
  · change R ≤ ‖v*z‖
    simpa only [norm_mul,hv,one_mul] using hz
  · exact mul_left_cancel₀ (inv_ne_zero hv0) he

theorem rotatedExteriorInverse_power (p : ℂ[X]) (f : ℂ → ℂ) (v w : ℂ) (hv : v≠0)
    (hf : p.eval (f (v*w))=(v*w)^p.natDegree) :
    (p.scaleRoots v⁻¹).eval (rotatedExteriorInverse f v w)=w^p.natDegree := by
  rw [rotatedExteriorInverse,scaleRoots_eval_mul,hf,mul_pow,← mul_assoc,
    inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hv),one_mul]

theorem rotatedExteriorInverse_position_norm (f : ℂ → ℂ) (v w : ℂ) (hv : ‖v‖=1) :
    ‖rotatedExteriorInverse f v w-w‖=‖f (v*w)-v*w‖ := by
  have hv0 : v≠0 := by intro h; simp [h] at hv
  rw [show rotatedExteriorInverse f v w-w=v⁻¹*(f (v*w)-v*w) by
    dsimp [rotatedExteriorInverse]; field_simp]
  simp only [norm_mul,norm_inv,hv,inv_one,one_mul]

theorem rotatedExteriorInverse_derivative_bound (f : ℂ → ℂ) (C R : ℝ)
    (han : ∀ w : ℂ, R ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hb : ∀ w : ℂ, R ≤ ‖w‖ → ‖deriv f w-1‖ ≤ C/‖w‖^2)
    (v : ℂ) (hv : ‖v‖=1) (w : ℂ) (hw : R ≤ ‖w‖) :
    ‖deriv (rotatedExteriorInverse f v) w-1‖ ≤ C/‖w‖^2 := by
  have hv0 : v≠0 := by intro h; simp [h] at hv
  have hn : ‖v*w‖=‖w‖ := by rw [norm_mul,hv,one_mul]
  have hR : R ≤ ‖v*w‖ := by rwa [hn]
  rw [rotatedExteriorInverse_derivative f v w hv0 (han _ hR)]
  simpa only [hn] using hb (v*w) hR

end EHP
