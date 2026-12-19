module

public import EHP.ComplexAreaSubstitution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Real MeasureTheory Set
open scoped Topology ENNReal

namespace EHP

def ellipticMap (z : ℂ) : ℂ := (1 + Complex.cosh z)/2

def ellipticStrip : Set ℂ := {z | 0 < z.re ∧ z.im ∈ Ioo (0 : ℝ) Real.pi}

theorem measurableSet_ellipticStrip : MeasurableSet ellipticStrip := by
  exact (measurableSet_Ioi.preimage Complex.measurable_re).inter
    (measurableSet_Ioo.preimage Complex.measurable_im)

theorem ellipticMap_hasDerivAt (z : ℂ) :
    HasDerivAt ellipticMap (Complex.sinh z/2) z := by
  simpa only [ellipticMap] using! ((Complex.hasDerivAt_cosh z).const_add 1).div_const 2

theorem ellipticMap_coordinates (y θ : ℝ) :
    ellipticMap ((y : ℂ) + (θ : ℂ)*Complex.I) =
      (((1 + Real.cosh y * Real.cos θ)/2 : ℝ) : ℂ) +
        (((Real.sinh y * Real.sin θ)/2 : ℝ) : ℂ)*Complex.I := by
  unfold ellipticMap
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

theorem ellipticMap_norms (y θ : ℝ) (hy : 0 < y) :
    ‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I)‖ = (Real.cosh y + Real.cos θ)/2 ∧
    ‖ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I) - 1‖ = (Real.cosh y - Real.cos θ)/2 := by
  have hc : 1 < Real.cosh y := Real.one_lt_cosh.mpr hy.ne'
  have hr : 0 ≤ (Real.cosh y + Real.cos θ)/2 := by linarith [Real.neg_one_le_cos θ]
  have hq : 0 ≤ (Real.cosh y - Real.cos θ)/2 := by linarith [Real.cos_le_one θ]
  have hc2 := Real.cosh_sq_sub_sinh_sq y
  have hs2 := Real.sin_sq_add_cos_sq θ
  rw [ellipticMap_coordinates]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    linear_combination ((Real.cos θ)^2-1)/4 * hc2 + (Real.sinh y)^2/4 * hs2
  · apply (sq_eq_sq₀ (norm_nonneg _) hq).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    linear_combination ((Real.cos θ)^2-1)/4 * hc2 + (Real.sinh y)^2/4 * hs2

theorem ellipticMap_injOn : InjOn ellipticMap ellipticStrip := by
  intro z hz w hw he
  have hnz := ellipticMap_norms z.re z.im hz.1
  have hnw := ellipticMap_norms w.re w.im hw.1
  rw [Complex.re_add_im] at hnz hnw
  have hr : Real.cosh z.re = Real.cosh w.re := by rw [he] at hnz; linarith [hnz.1, hnz.2, hnw.1, hnw.2]
  have ht : Real.cos z.im = Real.cos w.im := by rw [he] at hnz; linarith [hnz.1, hnz.2, hnw.1, hnw.2]
  apply Complex.ext
  · exact Real.cosh_strictMonoOn.injOn hz.1.le hw.1.le hr
  · exact Real.strictAntiOn_cos.injOn ⟨hz.2.1.le, hz.2.2.le⟩
      ⟨hw.2.1.le, hw.2.2.le⟩ ht

theorem ellipticMap_im_pos {z : ℂ} (hz : z ∈ ellipticStrip) :
    0 < (ellipticMap z).im := by
  have he := congrArg Complex.im (ellipticMap_coordinates z.re z.im)
  rw [Complex.re_add_im] at he
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add] at he
  rw [he, add_zero]
  exact div_pos (mul_pos (Real.sinh_pos_iff.mpr hz.1)
    (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2)) (by norm_num : (0 : ℝ) < 2)

end EHP
