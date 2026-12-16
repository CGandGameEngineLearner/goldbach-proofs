module

public import EHP.InverseSpeedSquare
public import EHP.CriticalValueScaling

@[expose] public section

noncomputable section

open Polynomial Complex Set
open scoped ENNReal NNReal BigOperators

namespace EHP

/-- Scaling all roots gives an exact change of the full inverse-speed
sum, including critical fibres where this sum can be infinite. -/
theorem inverseSpeed_scaleRoots (p : ℂ[X]) (s w : ℂ) (hs : s ≠ 0) :
    inverseSpeed (p.scaleRoots s) (s^p.natDegree*w) =
      ENNReal.ofReal (‖s‖/‖s‖^p.natDegree) * inverseSpeed p w := by
  classical
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hsp : 0 < ‖s‖^p.natDegree := pow_pos hsn _
  have hder (z : ℂ) : (p.scaleRoots s).derivative.eval (s*z) =
      (s^p.natDegree/s)*p.derivative.eval z := by
    have h := scaleRoots_derivative_eval_mul p s z
    apply (mul_right_cancel₀ hs)
    rw [h]
    field_simp
  have hnorm (z : ℂ) :
      (‖(p.scaleRoots s).derivative.eval (s*z)‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (‖s‖^p.natDegree/‖s‖) *
          (‖p.derivative.eval z‖₊ : ℝ≥0∞) := by
    rw [hder, nnNorm_mul, ENNReal.coe_mul]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]
    simp only [coe_nnNorm, norm_div, norm_pow]
  simp only [inverseSpeed_eq_indicator_sum]
  rw [← (Equiv.mulLeft₀ s hs).tsum_eq]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  simp only [Equiv.mulLeft₀_apply, scaleRoots_eval_mul,
    show s^p.natDegree * p.eval z = s^p.natDegree * w ↔ p.eval z = w from
      ⟨fun eq => mul_left_cancel₀ (pow_ne_zero _ hs) eq,
       fun eq => congrArg (fun x : ℂ => s^p.natDegree * x) eq⟩]
  by_cases hz : p.eval z = w
  · simp only [hz, ite_true]
    rw [hnorm, ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top)
      (Or.inl ENNReal.ofReal_ne_top)]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos (div_pos hsp hsn), inv_div]
  · simp only [hz, ite_false, mul_zero]

end EHP
