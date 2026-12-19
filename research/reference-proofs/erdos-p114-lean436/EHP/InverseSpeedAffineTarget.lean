module

public import EHP.InverseSpeedSquare

@[expose] public section

noncomputable section

open Polynomial Complex Set
open scoped ENNReal NNReal

namespace EHP

/-- Exact target-affine covariance of the sum over the whole fibre,
including infinite inverse speed at a critical value. -/
theorem inverseSpeed_affine_target (p : ℂ[X]) (a b w : ℂ) (ha : a≠0) :
    inverseSpeed (C a*p+C b) w=
      (ENNReal.ofReal ‖a‖)⁻¹*inverseSpeed p ((w-b)/a) := by
  classical
  have htest (z : ℂ) : (C a*p+C b).eval z=w ↔ p.eval z=(w-b)/a := by
    simp only [eval_add,eval_mul,eval_C]
    rw [eq_div_iff ha]
    constructor <;> intro h <;> linear_combination h
  have hder (z : ℂ) : (‖(C a*p+C b).derivative.eval z‖₊:ℝ≥0∞)=
      ENNReal.ofReal ‖a‖*(‖p.derivative.eval z‖₊:ℝ≥0∞) := by
    simp only [derivative_add,derivative_C_mul,derivative_C,add_zero,eval_mul,
      eval_C,nnNorm_mul,ENNReal.coe_mul]
    rw [ENNReal.coe_nnreal_eq,coe_nnNorm]
  simp only [inverseSpeed_eq_indicator_sum]
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  by_cases hz : p.eval z=(w-b)/a
  · simp only [htest,hz,ite_true]
    rw [hder,ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
  · simp only [htest,hz,ite_false,mul_zero]

theorem inverseSpeed_affine_target_unit (p : ℂ[X]) (a b w : ℂ) (ha : ‖a‖=1) :
    inverseSpeed (C a*p+C b) w=inverseSpeed p ((w-b)/a) := by
  rw [inverseSpeed_affine_target p a b w (norm_pos_iff.mp (by rw [ha]; norm_num)),ha]
  norm_num

end EHP
