import Conjectures.TriangleLogSaving.Mbr10.Moments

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

def energyOn (R : Finset ι) (J : ι → V d) (w : V d) := ∑ i ∈ R, ⟪w,J i⟫^2

theorem nonneg (R : Finset ι) (J : ι → V d) (w : V d) :
    0 ≤ energyOn R J w := sum_nonneg fun _ _ => sq_nonneg _

def frameOp (R : Finset ι) (J : ι → V d) : V d →ₗ[ℝ] V d where
  toFun w := ∑ i ∈ R, ⟪w,J i⟫ • J i
  map_add' := by intro x y; simp only [inner_add_left,add_smul,sum_add_distrib]
  map_smul' := by
    intro a x
    simp only [real_inner_smul_left,mul_smul,smul_sum,RingHom.id_apply]

theorem frame_ip (R : Finset ι) (J : ι → V d) (w : V d) :
    ⟪w,frameOp R J w⟫ = energyOn R J w := by
  change ⟪w,∑ i ∈ R, ⟪w,J i⟫ • J i⟫ = _
  simp only [inner_sum,real_inner_smul_right,sq,energyOn]

variable {a : ℝ}

theorem coercive (h : Frame R J (a^2)) (w : V d) :
    a * ‖w‖ ≤ √(energyOn R J w) := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (nonneg _ _ _),mul_pow]
  exact h w

theorem inv_bound (ha : 0 < a) (h : Frame R J (a^2)) (w : V d) :
    a * √(energyOn R J w) ≤ ‖frameOp R J w‖ := by
  rcases (sqrt_nonneg (energyOn R J w)).eq_or_lt with h0|h0
  · rw [←h0,mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ h0
  calc
    _ = a * ⟪w,frameOp R J w⟫ := by
      rw [frame_ip,mul_left_comm,←sq,sq_sqrt (nonneg _ _ _)]
    _ ≤ a * (‖w‖ * ‖frameOp R J w‖) := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) ha.le
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (coercive h w) (norm_nonneg _)

theorem onto (ha : 0 < a) (h : Frame R J (a^2)) :
    Function.Surjective (frameOp R J) := by
  apply LinearMap.surjective_of_injective
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  have hh := h w
  change a^2 * ‖w‖^2 ≤ energyOn R J w at hh
  rw [←frame_ip,hw,inner_zero_right] at hh
  by_contra hn
  have hpos := norm_pos_iff.mpr hn
  exact (not_lt.mpr hh) (by positivity)

def domain (R : Finset ι) (J : ι → V d) := {w | energyOn R J w ≤ 1}

theorem zero_mem (R : Finset ι) (J : ι → V d) : 0 ∈ domain R J := by
  simp [domain,energyOn]

theorem compact (ha : 1 ≤ a) (h : Frame R J (a^2)) : IsCompact (domain R J) := by
  have hc : Continuous (energyOn R J) := by unfold energyOn; fun_prop
  apply (isCompact_closedBall (0 : V d) 1).of_isClosed_subset
    (isClosed_le hc continuous_const)
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  have hh : energyOn R J w ≤ 1 := hw
  apply (le_mul_of_one_le_left (norm_nonneg w) ha).trans
  apply (coercive h w).trans
  exact Real.sqrt_le_one.mpr hh

end Correction

end MBR
end
