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

theorem solve {x : ℝ} (hx : 1 ≤ x) (h : Frame R J ((10*x)^2)) (H : V d → V d)
    (hc : Continuous H) (hz : H 0 = 0)
    (hl : ∀ v ∈ domain R J, ∀ w ∈ domain R J,
      ‖H v - H w‖ ≤ 2*x*√(energyOn R J (v-w))) (b : V d) (hb : ‖b‖ ≤ 4*x) :
    ∃ w ∈ domain R J, frameOp R J w + H w = b := by
  have hx' : 0 < 10*x := by linarith
  let A := frameOp R J
  let f := fun w => b - H w - A w
  have ha : Continuous A := A.continuous_of_finiteDimensional
  have hf : Continuous (fun w => ‖f w‖) := ((continuous_const.sub hc).sub ha).norm
  obtain ⟨w,hw,hmin⟩ := (compact (by linarith) h).exists_isMinOn
    ⟨0,zero_mem R J⟩ hf.continuousOn
  have hh : ‖H w‖ ≤ 2*x := by
    have he := hl _ hw _ (zero_mem R J)
    rw [hz,sub_zero,sub_zero] at he
    exact he.trans (mul_le_of_le_one_right (by linarith) (sqrt_le_one.mpr hw))
  obtain ⟨v,hv⟩ := onto hx' h (b-H w)
  change A v = b-H w at hv
  have hmv : v ∈ domain R J := by
    apply sqrt_le_one.mp
    apply le_of_mul_le_mul_left _ hx'
    have hv' := inv_bound hx' h v
    change 10*x*√(energyOn R J v) ≤ ‖A v‖ at hv'
    rw [hv] at hv'
    rw [mul_one]
    linarith only [hv',norm_sub_le b (H w),hb,hh,hx]
  have hm : ‖f w‖ ≤ ‖f v‖ := hmin hmv
  have h₁ : f w = A (v-w) := by rw [map_sub,hv]
  have h₂ : f v = H w - H v := by unfold f;rw [hv];abel
  have he := hl _ hmv _ hw
  have hu : 10*x * √(energyOn R J (v-w)) ≤ ‖f w‖ := by
    rw [h₁]
    exact inv_bound hx' h _
  rw [h₂,norm_sub_rev (H w) (H v)] at hm
  have hf0 : f w = 0 := norm_eq_zero.mp (le_antisymm (by linarith only [hu,hm,he]) (norm_nonneg _))
  refine ⟨w,hw,?_⟩
  unfold f at hf0
  rw [sub_eq_zero,sub_eq_iff_eq_add] at hf0
  exact hf0.symm

end Correction

end MBR
end
