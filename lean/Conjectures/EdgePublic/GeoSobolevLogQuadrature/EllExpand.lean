import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllPairSmooth
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSpinTaylor

noncomputable section
namespace GSQ
open scoped ContDiff

def ellForm (s : ℝ) (ξ h u : ℂ) (w a : ℝ) (f : ℂ → ℝ) (χ : ℝ)
    (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) : ℝ :=
  let η := (s : ℂ) * ξ
  let J := ellJMean η h u w a f
  c₀ * ((ellMain η u w f - a*J) * spinRem s ξ h) +
  c₁ * (ellRise η u w f * spin ξ h) +
  c₂ * (J * spin ξ h) +
  c₃ * ((1-χ) * (f u * ellMassG * spin ξ h)) +
  c₄ * J + c₅ * ellDMean η h u w a f

lemma ellForm_scale (s : ℝ) (ξ h u : ℂ) (w a : ℝ) (f : ℂ → ℝ) (χ : ℝ)
    (c₀ c₁ c₂ c₃ c₄ c₅ d : ℝ) :
    ellForm s ξ h u w a f χ (d*c₀) (d*c₁) (d*c₂) (d*c₃) (d*c₄) (d*c₅) =
    d * ellForm s ξ h u w a f χ c₀ c₁ c₂ c₃ c₄ c₅ := by
  unfold ellForm
  ring

lemma ellNear_expand {s : ℝ} {ξ h : ℂ} (he : ‖(s:ℂ) * ξ‖ < 1) (hh : h ≠ 0)
    (u : ℂ) (w a : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (χ : ℝ) :
    ellNear (s * ξ) h u w a f - 2*s*ellMassG*f u*χ*spin ξ h =
    ellForm s ξ h u w a f χ (s^2) (2*s*w) (-2*s*a) (2*s) (2*a*Real.log a) (2*a) := by
  unfold ellNear ellForm
  dsimp only
  rw [ellL_taylor he hh, ellMain_expand _ _ _ hf]
  ring

lemma ellPair_expand {s W t : ℝ} {ξ h : ℂ} (he : ‖(s:ℂ) * ξ‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (ht : 0 < t) (hs : |ellShift (s * ξ) h (t/W)| ≤ 64)
    (p : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (χ : ℝ) :
    ellPair (s * ξ) W T f p (p+t*h) - 2*s*ellMassG*f (p/T)*χ*spin ξ ((t:ℂ)*h) =
    ellForm s ξ h (p/T) (W/T) (t/W) f χ (s^2) (2*s*(W/T)) (-2*s*(t/W)) (2*s)
      (2*(t/W)*Real.log (t/W)) (2*(t/W)) := by
  rw [ellPair_near he hh hW ht hs p T hf.continuous, spin_scale ht.ne']
  exact ellNear_expand he hh _ _ _ hf χ

end GSQ
