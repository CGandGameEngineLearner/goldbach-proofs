import Conjectures.TriangleLogSaving.Ot01.Base
import Conjectures.TriangleLogSaving.Ou01.Bridge
import Conjectures.TriangleLogSaving.Ou01.Support

namespace OT01
open Finset PairErasure

/- The first two supplementary rows of OU01 complete B to a basis.
   Multiply its ten verified relations by this integer matrix. On the
   last ten readings the product is diagonal, with nonzero entries. -/
private def matrix : List (List ℤ) := [
  [0,-3,0,-3,-13,-3,-3,-3,-3,-3],
  [0,-3,20,-3,-3,-3,-3,-3,-3,-3],
  [0,-1,0,-1,-1,-1,-1,-1,-5,-1],
  [0,-5,0,-1,-1,-1,-1,-1,-1,-1],
  [0,-2,0,-2,-2,-2,-2,-2,-2,-7],
  [0,-3,0,-3,-3,-3,-3,-13,-3,-3],
  [0,1,0,1,1,-9,1,1,1,1],
  [0,-1,0,-1,-1,-1,-6,-1,-1,-1],
  [0,-3,0,-23,-3,-3,-3,-3,-3,-3],
  [15011560,6183369,2200520,7559349,4424689,-1371371,3459169,802809,9856489,6696109]]

private def entry (j a : ℕ) : ℤ :=
  (matrix.getD (j-171) []).getD (a-171) 0
private def mult (j k : ℕ) : ℤ := ∑ a ∈ checks, entry j a * z a k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem diagonal :
    ∀ j ∈ checks, mult j j ≠ 0 ∧ ∀ k ∈ checks, k ≠ j → mult j k = 0 := by
  decide +kernel

private theorem accumulated (j : ℕ) (d : ℕ → ℝ) :
    ∑ k ∈ PairErasure.I, (mult j k : ℝ) * PairErasure.lin d k = 0 := by
  simp only [mult,Int.cast_sum, Int.cast_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro a ha
  rw [← mul_sum,relation d ha,mul_zero]

set_option maxRecDepth 4096 in
theorem core_full {d : ℕ → ℝ} (hd : ∀ C ∈ B, lin C d = 0)
    (h₀ : lin (row 169) d = 0) (h₁ : lin (row 170) d = 0) : ∀ x ∈ D, d x = 0 := by
  have outside (k : ℕ) (hk : k ∈ PairErasure.I) (hn : k ∉ checks) : PairErasure.lin d k = 0 := by
    by_cases e : k = 169
    · subst k
      exact h₀
    by_cases f : k = 170
    · subst k
      exact h₁
    have h : k ∈ core := by
      have h1 : k < 181 := mem_range.mp hk
      rw [checks, mem_Ico] at hn
      exact mem_range.mpr (show k < 169 by omega)
    change lin (row k) d = 0
    rw [same_row h]
    exact hd _ (mem_image_of_mem r (show label k ∈ old by rw [← relabel.1]; exact mem_image_of_mem _ h))
  have sub : checks ⊆ PairErasure.I := fun k hk => mem_range.mpr (mem_Ico.mp hk).2
  apply full_rank
  intro j hj
  by_cases hc : j ∈ checks
  · have e := accumulated j d
    rw [← sum_subset sub (fun k hk hn => by rw [outside k hk hn, mul_zero]),
      sum_eq_single_of_mem j hc (fun k hk ne => by
        rw [(diagonal j hc).2 k hk ne, Int.cast_zero, zero_mul])] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast (diagonal j hc).1)
  · exact outside j hj hc

end OT01
