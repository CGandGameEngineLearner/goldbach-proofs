import Conjectures.TriangleLogSaving.Mbr10.Stability
import Conjectures.TriangleLogSaving.Mbr10.Approximate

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

open Correction
variable {ι : Type} [DecidableEq ι] {U S R : Finset ι} {z y : ι → ℝ} {K : ℕ} {d B c : ℝ}

theorem repair (h : Sites K d B c z U S R) (hk : 2 ≤ K) (hl : 1 < log (ht K))
    (hc : 100 ≤ c * log (ht K))
    (hy : ∀ i ∈ U, y i ∈ Set.Ico (ht K) (2*ht K) ∧ |y i-z i| ≤ 1/log (ht K))
    (hr : ∀ i ∈ R, y i = z i)
    (hb : ‖(∑ i ∈ U, moment K (y i)) - ∑ i ∈ U, moment K (z i)‖ ≤ 4*(K:ℝ)) :
    ∃ x : ι → ℝ, (∀ i ∈ U, x i ∈ Set.Ico (ht K) (2*ht K) ∧ |x i-z i| ≤ 1/log (ht K)) ∧
      (∑ i ∈ U, moment K (x i)) = (∑ i ∈ U, moment K (z i)) ∧
      |stat U (ht K) y - stat U (ht K) x| ≤ 160 * U.card * √(U.card:ℝ) := by
  have hf : Frame R (fun i => jac K (z i)) ((10*(K:ℝ))^2) := by
    intro w
    apply le_trans _ (h.basis w)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold ht
    unfold ht at hc
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (K:ℝ))]
  rw [norm_sub_rev] at hb
  obtain ⟨t,hts,he⟩ := offsets hk hf _ hb
  let x := fun i => if i ∈ R then z i + t i/log (ht K) else y i
  have hx (i : ι) (hi : i ∈ U) :
      x i ∈ Set.Ico (ht K) (2*ht K) ∧ |x i-z i| ≤ 1/log (ht K) := by
    dsimp [x]
    split
    next hh => exact reserve_move hl (h.buffer _ (mem_union_right _ hh)) (offsets_small hts i hh)
    next => exact hy i hi
  have hr' (i : ι) (hi : i ∈ R) : x i = y i + t i/log (ht K) := by simp [x,hi,hr _ hi]
  have hu (i : ι) (_ : i ∈ U) (hn : i ∉ R) : x i = y i := ite_eq_right hn
  refine ⟨x,hx,?_,?_⟩
  · suffices (∑ i ∈ U, moment K (x i)) - ∑ i ∈ U, moment K (y i) =
        (∑ i ∈ U, moment K (z i)) - ∑ i ∈ U, moment K (y i) by exact sub_left_injective this
    rw [←he,←sum_sub_distrib,←sum_subset h.fixed
      (f:=fun i => moment K (x i) - moment K (y i))
      (fun i hi hn => by rw [hu i hi hn,sub_self])]
    apply sum_congr rfl
    intro i hi
    rw [hr' _ hi,hr _ hi]
  · have hT : 2 ≤ ht K := (by exact_mod_cast hk : (2:ℝ) ≤ K).trans (ht_ge (by omega))
    exact stable hT hl.le (fun i hi => (hx i hi).1) (fun i hi => (hy i hi).1)
      (reserve_sum (by linarith) h.fixed hts hr' hu)


end MBR
end
