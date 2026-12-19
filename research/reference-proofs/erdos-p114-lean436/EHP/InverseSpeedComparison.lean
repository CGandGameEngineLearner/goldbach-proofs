module

public import EHP.UniformInverseSpeedRpow
public import EHP.DyadicTailIntegral
public import EHP.CircleThroughZeroGrowth

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace EHP

theorem inverseSpeed_pair_rpow_error (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hd : q.natDegree = p.natDegree)
    (hcp : IsCentered p) (hcq : IsCentered q)
    (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hpc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (hqc : ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀)
    (w : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖) :
    |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal| ≤
      2 * (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
        ‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹) := by
  have Hp := (inverseSpeed_uniform_rpow_error p hp hn hcp C₀ hC hpc w hw).2.2
  have Hq := (inverseSpeed_uniform_rpow_error q hq (by rwa [hd]) hcq C₀ hC hqc w
    (by simpa only [hd] using hw)).2.2
  rw [hd] at Hq
  calc
    |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal| ≤
        |(inverseSpeed p w).toReal - ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)| +
        |(inverseSpeed q w).toReal - ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)| := by
      simpa only [abs_sub_comm (‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1))] using
        abs_sub_le (inverseSpeed p w).toReal
          (‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)) (inverseSpeed q w).toReal
    _ ≤ _ := by linarith

/-- The integrated error is uniform over all nondegenerate circles
through the target origin, irrespective of their radii. -/
theorem inverseSpeed_pair_circle_tail (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hd : q.natDegree = p.natDegree)
    (hcp : IsCentered p) (hcq : IsCentered q)
    (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hpc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (hqc : ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0)
    (R : ℝ) (hR : 0 < R)
    (hlarge : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < R) :
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖},
      ENNReal.ofReal |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal|
        ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t))) ≤
      ENNReal.ofReal (8 * Real.pi *
        (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
        R ^ (-(p.natDegree : ℝ)⁻¹) / (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))) := by
  let K := ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)
  have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  have hK : 0 ≤ K := mul_nonneg (by positivity) (mul_nonneg (by linarith) hC)
  have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have H := power_tail_lintegral_le
    ((μH[1] : Measure ℂ).restrict (circleThroughZero a t))
    (2 * Real.pi) (by positivity) (circleThroughZero_measure_growth a ha t ht)
    (p.natDegree : ℝ)⁻¹ R hx hR
  calc
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖},
      ENNReal.ofReal |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal|
        ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t))) ≤
        ∫⁻ w in {w : ℂ | R ≤ ‖w‖},
          ENNReal.ofReal (2 * K) * ENNReal.ofReal (‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹))
            ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t)) := by
      apply setLIntegral_mono' (isClosed_le continuous_const continuous_norm).measurableSet
      intro w hw
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (inverseSpeed_pair_rpow_error p q hp hq hn hd hcp hcq C₀ hC hpc hqc w
          (hlarge.trans_le hw))
    _ ≤ ENNReal.ofReal (2 * K) *
        ENNReal.ofReal (2 * (2 * Real.pi) * R ^ (-(p.natDegree : ℝ)⁻¹) /
          (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left H zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [K]
      ring

end EHP
