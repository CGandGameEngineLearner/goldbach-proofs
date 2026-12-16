module

public import EHP.SamplingJacobian
public import EHP.InverseLinePlaneNull

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

def samplingDirection (f : ℂ → ℂ) (k j : ℕ) (z : ℂ) : ℝ :=
  (Real.pi/2-projectiveArgument (f z)+(j : ℝ)*Real.pi)/(k : ℝ)

def samplingPlaneMap (f : ℂ → ℂ) (k j : ℕ) (z : ℂ) : ℂ :=
  (samplingDirection f k j z : ℂ)+
    ((Complex.exp (-(samplingDirection f k j z : ℂ)*Complex.I)*z).im : ℂ)*Complex.I

theorem samplingDirection_mem (f : ℂ → ℂ) (k j : ℕ) (hk : 0 < k)
    (hj : j < k) (z : ℂ) : samplingDirection f k j z ∈ Ioo (0 : ℝ) Real.pi := by
  have ha := projectiveArgument_mem (f z)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hjR : (j : ℝ)+1 ≤ k := by exact_mod_cast hj
  dsimp [samplingDirection]
  constructor
  · apply div_pos _ hkR
    nlinarith [Real.pi_pos,show (0 : ℝ) ≤ j by positivity,ha.2]
  · apply (div_lt_iff₀ hkR).mpr
    nlinarith [Real.pi_pos,ha.1]

theorem samplingDirection_hasStrictFDerivAt {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasStrictDerivAt f d z) (hz : (f z).re ≠ 0) (k j : ℕ) :
    HasStrictFDerivAt (samplingDirection f k j)
      (samplingDirectionDerivative k (d/f z)) z := by
  have ha := projectiveArgument_hasStrictFDerivAt hf hz
  have h := ((ha.const_sub (Real.pi/2)).add_const ((j : ℝ)*Real.pi)).const_smul
    ((k : ℝ)⁻¹)
  convert! h using 1
  · funext x
    simp only [samplingDirection,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  · ext v
    simp [samplingDirectionDerivative,imaginaryProductCLM,smul_eq_mul]

theorem samplingPlaneMap_hasStrictFDerivAt {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasStrictDerivAt f d z) (hz : (f z).re ≠ 0) (k j : ℕ) :
    HasStrictFDerivAt (samplingPlaneMap f k j)
      (samplingPlaneDerivative k (samplingDirection f k j z) z (d/f z)) z := by
  let θ := samplingDirection f k j
  have ht := samplingDirection_hasStrictFDerivAt hf hz k j
  have hc := Complex.ofRealCLM.hasStrictFDerivAt.comp z ht
  have hp := hc.mul_const (-Complex.I)
  have he := ((Complex.hasStrictDerivAt_exp ((θ z : ℂ)*(-Complex.I))).hasStrictFDerivAt.restrictScalars ℝ).comp z hp
  have hm := he.mul (hasStrictFDerivAt_id (𝕜 := ℝ) z)
  have hi := Complex.imCLM.hasStrictFDerivAt.comp z hm
  have hv := (Complex.ofRealCLM.hasStrictFDerivAt.comp z hi).mul_const Complex.I
  have h := hc.add hv
  convert! h using 1
  · funext w
    dsimp [samplingPlaneMap,θ]
    congr 3
    congr 1
    ring
  · ext w
    dsimp [samplingPlaneDerivative,complexRowPair,θ]
    simp only [add_apply,sub_apply,
      smul_apply,ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply,Complex.imCLM_apply,
      ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    rw [show ((samplingDirection f k j z : ℂ)*(-Complex.I)) =
      -(samplingDirection f k j z : ℂ)*Complex.I by ring]
    apply Complex.ext <;>
      simp [imaginaryProductCLM,samplingDirectionDerivative,Complex.mul_re,Complex.mul_im,
        Complex.real_smul]; ring

end EHP
