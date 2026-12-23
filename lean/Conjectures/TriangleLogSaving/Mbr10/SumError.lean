import Conjectures.TriangleLogSaving.Mbr10.Remainder
import Conjectures.TriangleLogSaving.Mbr10.RightInverse

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter MBarLog
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR

namespace Correction
variable {ι d : Type} [Fintype d] {R : Finset ι} {J : ι → V d}

theorem dual_sum {v : V d} (hv : v ∈ domain R J) (w : V d) :
    (∑ i ∈ R, |⟪v,J i⟫| * |⟪w,J i⟫|) ≤ √(energyOn R J w) := by
  have h := sum_mul_sq_le_sq_mul_sq R (fun i => |⟪v,J i⟫|) (fun i => |⟪w,J i⟫|)
  simp only [sq_abs] at h
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (nonneg _ _ _)]
  exact h.trans (mul_le_of_le_one_left (nonneg R J w) hv)

theorem dual_diff {v w : V d} (hv : v ∈ domain R J) (hw : w ∈ domain R J) :
    (∑ i ∈ R, (|⟪v,J i⟫| + |⟪w,J i⟫|) * |⟪v,J i⟫ - ⟪w,J i⟫|) ≤
      2 * √(energyOn R J (v-w)) := by
  simp only [←inner_sub_left,add_mul,sum_add_distrib,two_mul]
  exact add_le_add (dual_sum hv _) (dual_sum hw _)

theorem moment_cont (K : ℕ) : Continuous (moment K) := by
  unfold moment pairC vec
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro p
  split <;> unfold wave <;> fun_prop

variable {K : ℕ}

def errors (R : Finset ι) (z : ι → ℝ) (J : ι → V (Axis K)) (w : V (Axis K)) :=
  ∑ i ∈ R, residualTerm K (z i) ⟪w,J i⟫

theorem errors_cont (R : Finset ι) (z : ι → ℝ) (J : ι → V (Axis K)) :
    Continuous (errors R z J) := by
  have hc := moment_cont K
  unfold errors residualTerm
  fun_prop

theorem errors_zero (R : Finset ι) (z : ι → ℝ) (J : ι → V (Axis K)) :
    errors R z J 0 = 0 := by simp [errors,residualTerm]

theorem errors_lip (hK : 2 ≤ K) (z : ι → ℝ) {J : ι → V (Axis K)} {v w : V (Axis K)}
    (hv : v ∈ domain R J) (hw : w ∈ domain R J) :
    ‖errors R z J v - errors R z J w‖ ≤ 2*(K:ℝ)*√(energyOn R J (v-w)) := by
  rw [errors,errors,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have h₁ := sum_le_sum (s:=R) fun i _ => residual_lip hK (z i) ⟪v,J i⟫ ⟪w,J i⟫
  rw [←mul_sum] at h₁
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_left (dual_diff hv hw) (sqrt_nonneg _)).trans
  rw [←mul_assoc,mul_comm _ 2]
  have h : 1 ≤ (K:ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
    (by norm_num)) (sqrt_nonneg _)

end Correction

end MBR
end
