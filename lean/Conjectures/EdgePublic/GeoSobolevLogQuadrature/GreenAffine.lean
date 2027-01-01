import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenPair

noncomputable section
namespace GSQ
open Set MeasureTheory Filter Topology Metric
open scoped ENat

namespace Green

lemma d_shift {f : ℂ → ℝ} (c : ℂ) (t : ℝ) (u p : ℂ)
    (hf : DifferentiableAt ℝ f (c + t • p)) :
    fderiv ℝ (fun z : ℂ => f (c + t • z)) p u = t * fderiv ℝ f (c + t • p) u := by
  have hg : HasFDerivAt (fun z : ℂ => c + t • z)
      (t • ContinuousLinearMap.id ℝ ℂ) p := ((hasFDerivAt_id (𝕜 := ℝ) p).const_smul t).const_add c
  rw [show fderiv ℝ (fun z : ℂ => f (c + t • z)) p =
    (fderiv ℝ f (c + t • p)).comp (t • ContinuousLinearMap.id ℝ ℂ) from
      (hf.hasFDerivAt.comp p hg).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

lemma lap_shift {f : ℂ → ℝ} (c : ℂ) (t : ℝ) (p : ℂ)
    (hf : ContDiff ℝ 2 f) :
    lap (fun z : ℂ => f (c + t • z)) p = t^2 * lap f (c + t • p) := by
  have he (u : ℂ) :
      fderiv ℝ (fun z => fderiv ℝ (fun x => f (c + t • x)) z u) p u =
      t^2 * fderiv ℝ (fun z => fderiv ℝ f z u) (c+t • p) u := by
    have h1 : Differentiable ℝ (fun z => fderiv ℝ f z u) :=
      (show ContDiff ℝ 1 (fun z => fderiv ℝ f z u) from
        (hf.fderiv_right (by norm_num : (1+1 : WithTop ℕ∞) ≤ 2)).clm_apply contDiff_const).differentiable
          (by norm_num)
    have h2 : Differentiable ℝ (fun z : ℂ => fderiv ℝ f (c + t • z) u) :=
      h1.comp (f := fun z : ℂ => c + t • z) (by fun_prop)
    have hs : (fun z => fderiv ℝ (fun x => f (c + t • x)) z u) =
        fun z => t * fderiv ℝ f (c + t • z) u :=
      funext fun z => d_shift c t u z (hf.differentiable (by norm_num) _)
    rw [hs, fderiv_const_mul (h2 p), smul_apply,smul_eq_mul,
      d_shift (f := fun z => fderiv ℝ f z u) c t u p (h1 _)]
    ring
  rw [lap, lap, he 1, he Complex.I, mul_add]

lemma lap_mul {f : ℂ → ℝ} (A : ℝ) (p : ℂ)
    (hf : ContDiffAt ℝ 2 f p) : lap (fun z => A * f z) p = A * lap f p := by
  have he (u : ℂ) : fderiv ℝ (fun z => fderiv ℝ (fun w => A * f w) z u) p u =
      A * fderiv ℝ (fun z => fderiv ℝ f z u) p u := by
    have hs : (fun z => fderiv ℝ (fun w => A * f w) z u) =ᶠ[𝓝 p]
        fun z => A * fderiv ℝ f z u := by
      filter_upwards [hf.eventually (by norm_num)] with z hz
      rw [fderiv_const_mul (hz.differentiableAt (by norm_num)), smul_apply, smul_eq_mul]
    have hd : ContDiffAt ℝ 1 (fun z => fderiv ℝ f z u) p :=
      (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    rw [hs.fderiv_eq, fderiv_const_mul (hd.differentiableAt (by norm_num)), smul_apply, smul_eq_mul]
  rw [lap,lap,he 1,he Complex.I,mul_add]

lemma lap_congr {f g : ℂ → ℝ} {p : ℂ} (he : f =ᶠ[𝓝 p] g) : lap f p = lap g p := by
  have hd (u : ℂ) : (fun z => fderiv ℝ f z u) =ᶠ[𝓝 p] fun z => fderiv ℝ g z u := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with z hz
    rw [hz]
  rw [lap,lap,(hd 1).fderiv_eq,(hd Complex.I).fderiv_eq]

end Green
end GSQ
