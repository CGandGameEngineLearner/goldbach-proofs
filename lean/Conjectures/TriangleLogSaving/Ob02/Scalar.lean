import Conjectures.TriangleLogSaving.Ob02.NxData
namespace OBTwo
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma linear {S : Finset ℕ} (s : S ⊆ D) (f : ℕ → ℝ) :
    lin S f = (∑ x ∈ D, f x) - 2 * ∑ x ∈ S, f x := by
  have e : D.filter (· ∈ S) = S := by
    ext x
    simp only [mem_filter, and_iff_right_of_imp (fun h => s h)]
  unfold lin
  conv_rhs => rw [← e,sum_filter,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma subR {i : ℕ} (hi : i ∈ I) : R i ⊆ D :=
  fun x hx => mem_range.mpr (subtest ⟨i,mem_range.mp hi⟩ x hx)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma subC : C ⊆ D := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma subE : E ⊆ D := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma subU {i : ℕ} (hi : i ∈ J) : U i ⊆ D := by
  have lt : i < 177 := mem_range.mp hi
  unfold U
  split
  · exact subC
  split
  · exact subE
  exact subR (mem_range.mpr (by omega : i < 175))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma oldU {i : ℕ} (hi : i ∈ I) : U i = R i := by
  have lt : i < 175 := mem_range.mp hi
  simp only [U,ite_eq_right (show i ≠ 175 by omega),ite_eq_right (show i ≠ 176 by omega)]
end OBTwo
