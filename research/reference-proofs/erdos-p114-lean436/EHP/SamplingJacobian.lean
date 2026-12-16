module

public import EHP.PlaneMultiplicity
public import EHP.ProjectiveArgument
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

theorem complex_real_linear_det (d : ℂ →L[ℝ] ℂ) :
    d.det = (d 1).re*(d Complex.I).im-(d Complex.I).re*(d 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

def complexRowPair (a b : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp a + (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp b

@[simp] theorem complexRowPair_apply (a b : ℂ →L[ℝ] ℝ) (z : ℂ) :
    complexRowPair a b z = (a z : ℂ)+(b z : ℂ)*Complex.I := by
  simp [complexRowPair, Complex.real_smul]

theorem complexRowPair_det (a b : ℂ →L[ℝ] ℝ) :
    (complexRowPair a b).det = a 1*b Complex.I-a Complex.I*b 1 := by
  rw [complex_real_linear_det]
  simp

def imaginaryProductCLM (V : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ V).restrictScalars ℝ)

@[simp] theorem imaginaryProductCLM_apply (V z : ℂ) :
    imaginaryProductCLM V z = (z*V).im := rfl

theorem projectiveArgument_hasStrictFDerivAt {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasStrictDerivAt f d z) (hz : (f z).re ≠ 0) :
    HasStrictFDerivAt (fun x => projectiveArgument (f x))
      (imaginaryProductCLM (d/f z)) z := by
  let D := (ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ
  have hD : HasStrictFDerivAt f D z := hf.hasStrictFDerivAt.restrictScalars ℝ
  have hr := Complex.reCLM.hasStrictFDerivAt.comp z hD
  have hi := Complex.imCLM.hasStrictFDerivAt.comp z hD
  have hquot := hi.mul ((hasStrictDerivAt_inv hz).comp_hasStrictFDerivAt z hr)
  have h := (Real.hasStrictDerivAt_arctan ((f z).im/(f z).re)).comp_hasStrictFDerivAt z
    hquot
  convert! h using 1
  ext v
  dsimp [imaginaryProductCLM,D]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul]
  have hDv : ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) v = v*d := rfl
  rw [hDv]
  rw [Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  have hsq : (f z).re*(f z).re+(f z).im*(f z).im ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hz,sq_nonneg (f z).im]
  simp only [Complex.mul_re,Complex.mul_im]
  field_simp
  ring

def samplingDirectionDerivative (k : ℕ) (V : ℂ) : ℂ →L[ℝ] ℝ :=
  (-((k : ℝ)⁻¹)) • imaginaryProductCLM V

def samplingPlaneDerivative (k : ℕ) (θ : ℝ) (z V : ℂ) : ℂ →L[ℝ] ℂ :=
  complexRowPair (samplingDirectionDerivative k V)
    (imaginaryProductCLM (Complex.exp (-(θ : ℂ)*Complex.I))-
      (Complex.exp (-(θ : ℂ)*Complex.I)*z).re • samplingDirectionDerivative k V)

theorem samplingPlaneDerivative_det (k : ℕ) (θ : ℝ) (z V : ℂ) :
    (samplingPlaneDerivative k θ z V).det =
      -(Complex.exp ((θ : ℂ)*Complex.I)*V).im/(k : ℝ) := by
  rw [samplingPlaneDerivative,complexRowPair_det]
  simp only [samplingDirectionDerivative, smul_apply,
    imaginaryProductCLM_apply, sub_apply, smul_eq_mul,
    one_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, Complex.exp_re,Complex.exp_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,mul_zero,sub_zero,
    zero_sub,mul_one,add_zero,Real.exp_zero,Real.cos_neg,Real.sin_neg]
  ring_nf
  simp [Real.exp_zero]

end EHP
