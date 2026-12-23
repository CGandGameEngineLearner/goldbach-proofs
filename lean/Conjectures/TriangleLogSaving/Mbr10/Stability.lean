import Conjectures.TriangleLogSaving.Mbr10.Cost
import Conjectures.TriangleLogSaving.Mbr10.Offsets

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
variable {ι : Type} {R U : Finset ι} {x y z t : ι → ℝ} {T : ℝ}

theorem stable (hT : 2 ≤ T) (hl : 1 ≤ log T)
    (hx : ∀ i ∈ U, x i ∈ Set.Ico T (2*T)) (hy : ∀ i ∈ U, y i ∈ Set.Ico T (2*T))
    (hs : ∑ i ∈ U, log T * |x i - y i| ≤ √(U.card:ℝ)) :
    |stat U T y - stat U T x| ≤ 160 * U.card * √(U.card:ℝ) := by
  rw [abs_sub_comm,stat,stat,←sum_sub_distrib]
  let f := fun i => log T * |x i - y i|
  calc
    _ ≤ ∑ i ∈ U, ∑ j ∈ U, (80*f i + 80*f j) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i hi
      rw [←sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j hj
      apply (Kernel.entry_lip hT hl (Set.Ico_subset_Icc_self (hx _ hi))
        (Set.Ico_subset_Icc_self (hy _ hi)) (Set.Ico_subset_Icc_self (hx _ hj))
        (Set.Ico_subset_Icc_self (hy _ hj))).trans
      unfold f
      exact le_of_eq (by ring)
    _ = 160 * U.card * ∑ i ∈ U, f i := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem reserve_move (hl : 1 < log T) {s u : ℝ} (hs : s ∈ Set.Icc (T+1) (2*T-1))
    (hu : |u| ≤ 1) :
    s + u/log T ∈ Set.Ico T (2*T) ∧ |s + u/log T - s| ≤ 1/log T := by
  have hl' : 0 < log T := by linarith
  have hh : |u/log T| ≤ 1/log T := by
    rw [abs_div,abs_of_pos hl']
    exact div_le_div_of_nonneg_right hu hl'.le
  have hu' := abs_lt.mp (hh.trans_lt ((div_lt_one hl').mpr hl))
  rw [add_sub_cancel_left]
  exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,hh⟩

theorem reserve_sum (hl : 0 < log T) (hR : R ⊆ U) (ht : ∑ i ∈ R, (t i)^2 ≤ 1)
    (hr : ∀ i ∈ R, x i = y i + t i/log T) (hu : ∀ i ∈ U, i ∉ R → x i = y i) :
    ∑ i ∈ U, log T * |x i - y i| ≤ √(U.card:ℝ) := by
  rw [←sum_subset hR (fun i hi hn => by rw [hu i hi hn,sub_self,abs_zero,mul_zero])]
  apply le_trans _ (offsets_sum hR ht)
  apply sum_le_sum
  intro i hi
  rw [hr _ hi,add_sub_cancel_left,abs_div,abs_of_pos hl,mul_div_cancel₀ _ hl.ne']

end Correction

end MBR
end
