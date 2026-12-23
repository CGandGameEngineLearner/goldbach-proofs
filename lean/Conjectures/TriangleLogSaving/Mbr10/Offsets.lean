import Conjectures.TriangleLogSaving.Mbr10.SumError
import Conjectures.TriangleLogSaving.Mbr10.Nonlinear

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
variable {ι : Type} {K : ℕ} {R : Finset ι} {z : ι → ℝ}

theorem offsets (hk : 2 ≤ K)
    (h : Frame R (fun i => jac K (z i)) ((10*(K:ℝ))^2))
    (b : V (Axis K)) (hb : ‖b‖ ≤ 4*(K:ℝ)) :
    ∃ t : ι → ℝ, (∑ i ∈ R, (t i)^2) ≤ 1 ∧
      (∑ i ∈ R, (moment K (z i + t i / log (ht K)) - moment K (z i))) = b := by
  let J := fun i => jac K (z i)
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  obtain ⟨w,hw,he⟩ := solve hK h (errors R z J) (errors_cont _ _ _) (errors_zero _ _ _)
    (fun v hv w hw => errors_lip hk z hv hw) b hb
  refine ⟨fun i => ⟪w,J i⟫,hw,?_⟩
  change (∑ i ∈ R, ⟪w,J i⟫ • J i) + ∑ i ∈ R, residualTerm K (z i) ⟪w,J i⟫ = b at he
  rw [←he,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [residualTerm]
  unfold J
  abel

theorem offsets_small {t : ι → ℝ} (h : ∑ i ∈ R, (t i)^2 ≤ 1) (i : ι) (hi : i ∈ R) :
    |t i| ≤ 1 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,one_pow]
  exact (single_le_sum (f:=fun j => (t j)^2) (fun _ _ => sq_nonneg _) hi).trans h

theorem offsets_sum {U : Finset ι} (hR : R ⊆ U) {t : ι → ℝ} (h : ∑ i ∈ R, (t i)^2 ≤ 1) :
    (∑ i ∈ R, |t i|) ≤ √(U.card:ℝ) := by
  have ht := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) (fun i => |t i|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at ht
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity)]
  apply ht.trans
  apply (mul_le_of_le_one_right (by positivity) h).trans
  exact_mod_cast card_le_card hR

end Correction

end MBR
end
