import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllProduct
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllRise

noncomputable section
namespace GSQ
open MeasureTheory Set
open scoped ContDiff

lemma ellPair_support {η : ℂ} {W T C : ℝ} (he : ‖η‖ ≤ 1/4)
    (hW : 0 < W) (hT : 0 < T) {f : ℂ → ℝ} (hf : ∀ u, C < ‖u‖ → f u = 0)
    {p : ℂ} (hp : C*T + 2*W ≤ ‖p‖) (q : ℂ) : ellPair η W T f p q = 0 := by
  have hz (y : ℂ) : f (y/T) = 0 ∨ ellWeight η W y p = 0 := by
    by_cases h : ellWeight η W y p = 0
    · exact Or.inr h
    left
    apply hf
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT, lt_div_iff₀ hT]
    linarith [ellWeight_local he hW h, norm_sub_norm_le p y]
  have h1 (z : ℂ) : f (ellA η z/T) * ellBoth η W (ellA η z) p q = 0 := by
    rcases hz (ellA η z) with h|h
    · rw [h, zero_mul]
    · rw [ellBoth, h, min_eq_left (ellWeight_mem _ _ _ _).1, mul_zero]
  have h2 (z : ℂ) : f (ellA η z/T) * ellCrossTerm η W p q (ellA η z) = 0 := by
    rcases hz (ellA η z) with h|h
    · rw [h, zero_mul]
    · rw [ellCrossTerm, ellOnly, h, zero_sub, max_eq_right (neg_nonpos.mpr
        (ellWeight_mem _ _ _ _).1), zero_mul, mul_zero]
  simp only [ellPair, ellAvg, h1, h2, integral_zero, mul_zero, zero_mul, add_zero]

lemma ellNear_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {η h u : E → ℂ} {w : E → ℝ} {f : E → ℂ → ℝ}
    (hU : IsOpen U) (he : ContDiffOn ℝ ∞ η U) (hh : ContDiffOn ℝ ∞ h U)
    (hu : ContDiffOn ℝ ∞ u U) (hw : ContDiffOn ℝ ∞ w U) (a : ℝ)
    (he1 : ∀ x ∈ U, ‖η x‖ < 1) (hh0 : ∀ x ∈ U, h x ≠ 0)
    (hf : ∀ x ∈ U, ∀ z, ContDiffAt ℝ ∞ f.uncurry (x,z)) :
    ContDiffOn ℝ ∞ (fun x => ellNear (η x) (h x) (u x) (w x) a (f x)) U := by
  have hj := ellJMean_on hU he hh hu hw (contDiffOn_const (c := a)) he1 hh0 hf
  have hd := ellDMean_on hU he hh hu hw (contDiffOn_const (c := a)) he1 hh0 hf
  have hm := ellMain_on hU he hu hw hf
  have hl : ContDiffOn ℝ ∞ (fun x => ellL (η x) (h x)) U := fun x hx =>
    (ellL_diff (he.contDiffAt (hU.mem_nhds hx)) (hh.contDiffAt (hU.mem_nhds hx))
      (he1 x hx) (hh0 x hx)).contDiffWithinAt
  exact ((hm.sub (contDiffOn_const.mul hj)).mul hl).add
    (contDiffOn_const.mul ((contDiffOn_const.mul hj).add (contDiffOn_const.mul hd)))

lemma ellPair_near_chart {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    {p q : ℂ} (hp : p ≠ q) (hq : ‖q-p‖ ≤ 10*W)
    (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    ellPair η W T f p q = ellNear η (q-p) (p/T) (W/T) (1/W) f := by
  have hh : q-p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hs : |ellShift η (q-p) (1/W)| ≤ 64 := by
    rw [ellShift, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)),
      div_mul_eq_mul_div, div_le_iff₀ hW]
    linarith [ellB_norm_le he (q-p)]
  simpa only [Complex.ofReal_one, one_mul, add_sub_cancel] using
    ellPair_near (by linarith : ‖η‖ < 1) hh hW zero_lt_one hs p T hf

end GSQ
