import Conjectures.TriangleLogSaving.Ob02.Scalar
namespace OBTwo
open Finset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma pattern : ∀ x : Fin 171, (∑ i ∈ range 28, if x.val ∈ L i then (-1:ℤ) else 1) = 22 := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma combined (w : ℕ → ℝ) : ∑ i ∈ range 28, lin (R i) w = 22 * ∑ x ∈ D, w x := by
  unfold lin
  rw [sum_comm,mul_sum]
  refine sum_congr rfl ?_
  intro x hx
  have t : (∑ i ∈ range 28, if x ∈ L i then (-1:ℝ) else 1) = 22 := by
    have h := congrArg (fun a : ℤ => (a : ℝ)) (pattern ⟨x,mem_range.mp hx⟩)
    push_cast at h
    exact h
  rw [← t,sum_mul]
  refine sum_congr rfl ?_
  intro i _
  simp only [R,List.mem_toFinset,ite_mul,neg_one_mul,one_mul]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma equalTotals (w v : ℕ → ℝ) (h : ∀ i ∈ I, lin (R i) w = lin (R i) v) :
    ∑ x ∈ D, w x = ∑ x ∈ D, v x := by
  have k : ∑ i ∈ range 28, lin (R i) w = ∑ i ∈ range 28, lin (R i) v := by
    refine sum_congr rfl ?_
    intro i hi
    exact h i (mem_range.mpr (lt_trans (mem_range.mp hi) (by decide : 28 < 175)))
  rw [combined, combined] at k
  exact mul_left_cancel₀ (by norm_num : (22:ℝ) ≠ 0) k
end OBTwo
