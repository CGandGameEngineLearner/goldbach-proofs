module

public import EHP.CircleToLineModelLimit

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Set Metric
open scoped ENNReal NNReal Pointwise ComplexConjugate

namespace EHP

/-- Exact power-model normalization for a circle through zero.
The coefficient is the positive real scaling of source arclength. -/
theorem power_circleThroughZero_length (n : ℕ) (hn : 0 < n)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : 0 < t) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹' circleThroughZero a t) =
      ENNReal.ofReal (t ^ (-(n : ℝ)⁻¹)) * length (model n) := by
  let r : ℝ := t ^ ((n : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hrpow : r ^ n = t := Real.rpow_inv_natCast_pow ht.le hn.ne'
  have hrc : (r : ℂ) ^ n = (t : ℂ) := by exact_mod_cast hrpow
  let b : ℂ := I * conj a
  have hb : ‖b‖ = 1 := by simp only [b, norm_mul, norm_I, norm_conj, ha, one_mul]
  let q : ℂ[X] := X ^ n - C b
  have hq : length q = length (model n) := by
    simpa only [extremalPolynomial, map_zero, sub_zero, q] using length_extremalPolynomial n hn 0 b hb
  have he : (fun z : ℂ => z ^ n) ⁻¹' circleThroughZero a t =
      (r : ℂ)⁻¹ • lemniscate q := by
    change _ = (fun z : ℂ => (r : ℂ)⁻¹ * z) '' lemniscate q
    ext z
    simp only [mem_preimage]
    constructor
    · intro hz
      refine ⟨(r : ℂ) * z, ?_, by simp only [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]⟩
      change ‖q.eval ((r : ℂ) * z)‖ = 1
      simp only [q, eval_sub, eval_pow, eval_X, eval_C, mul_pow, hrc]
      exact (circleThroughZero_norm_equivalence a (z ^ n) ha t ht.ne').mp hz
    · rintro ⟨w, hw, rfl⟩
      apply (circleThroughZero_norm_equivalence a _ ha t ht.ne').mpr
      change ‖q.eval w‖ = 1 at hw
      simp only [q, eval_sub, eval_pow, eval_X, eval_C] at hw
      rw [mul_pow, inv_pow, hrc, ← mul_assoc,
        mul_inv_cancel₀ (ofReal_ne_zero.mpr ht.ne'), one_mul]
      exact hw
  rw [he, Measure.hausdorffMeasure_smul₀ zero_le_one (inv_ne_zero hr0)]
  simp only [NNReal.rpow_one]
  change (‖(r : ℂ)⁻¹‖₊ : ℝ≥0∞) * length q = _
  rw [hq]
  congr 1
  have hnrm : ‖(r : ℂ)⁻¹‖ = t ^ (-(n : ℝ)⁻¹) := by
    rw [norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hr, Real.rpow_neg ht.le]
  rw [← coe_nnNorm] at hnrm
  rw [← hnrm, ENNReal.ofReal_coe_nnreal]

end EHP
