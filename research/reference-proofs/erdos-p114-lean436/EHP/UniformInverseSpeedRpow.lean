module

public import EHP.UniformInverseSpeed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

open Polynomial MeasureTheory
open scoped ENNReal NNReal

namespace EHP

/-- Real-power version of the coefficient-uniform inverse-speed bound. -/
theorem inverseSpeed_uniform_rpow_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (w : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖) :
    w ∉ criticalValues p ∧ inverseSpeed p w < ⊤ ∧
      |(inverseSpeed p w).toReal - ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)| ≤
        (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
          ‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹) := by
  have hn0 : p.natDegree ≠ 0 := by omega
  have hnR : (p.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hn1 : 1 ≤ p.natDegree := by omega
  have hnR2 : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  have hK : 0 ≤ (p.natDegree - 1 : ℝ) * C₀ := mul_nonneg (by linarith) hC
  have hw0 : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) hw
  let s := ‖w‖ ^ (p.natDegree : ℝ)⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos hw0 _
  have hspow : s ^ p.natDegree = ‖w‖ := Real.rpow_inv_natCast_pow hw0.le hn0
  obtain ⟨hr, hf, H⟩ := inverseSpeed_uniform_error p hp hn hcenter C₀ hC hc w hw s hs hspow
  refine ⟨hr, hf, ?_⟩
  have hm : 1 / s ^ (p.natDegree - 1) = ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hs.le]
    dsimp only [s]
    rw [← Real.rpow_mul hw0.le]
    congr 1
    rw [Nat.cast_sub hn1, Nat.cast_one]
    field_simp
    ring
  have he : (s ^ (p.natDegree + 1))⁻¹ = ‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hs.le]
    dsimp only [s]
    rw [← Real.rpow_mul hw0.le]
    congr 1
    push_cast
    field_simp
    ring
  simpa only [hm, div_eq_mul_inv, he] using H

end EHP
