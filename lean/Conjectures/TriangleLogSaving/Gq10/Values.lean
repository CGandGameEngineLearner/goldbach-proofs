import Conjectures.TriangleLogSaving.Gq10.Board

-- Adapted from our GQ05 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DenseQ

open scoped Topology

-- Adapted from our GL06 with the new score range.
theorem values (E B : Finset ℕ) (r : ℝ) (g : Fin 4 → ℕ → ℝ)
    (hg : ∀ i : Fin 3, ∀ x ∈ E, g i.castSucc x = 0 ∨ g i.castSucc x = 1)
    (hv : ∀ i : Fin 3, 49*r/200 ≤ ∑ x ∈ E ∩ B, g i.castSucc x ∧
       (∑ x ∈ E ∩ B, g i.castSucc x) ≤ 51*r/200)
    (h4 : 49*r/200 ≤ ∑ x ∈ E ∩ B, g 3 x) :
    (∀ i : Fin 3, 49*r/200 ≤ (((E.filter (fun x => g i.castSucc x = 1)) ∩ B).card:ℝ) ∧
       (((E.filter (fun x => g i.castSucc x = 1)) ∩ B).card:ℝ) ≤ 51*r/200) ∧
    49*r/100 ≤ ∑ x ∈ E ∩ B, ∑ i, (1/2:ℝ)*g i x := by
  constructor
  · intro i
    have e : (∑ x ∈ E ∩ B, g i.castSucc x) =
        (((E.filter (fun x => g i.castSucc x = 1)) ∩ B).card:ℝ) := by
      calc
        _ = ∑ x ∈ E ∩ B, if g i.castSucc x = 1 then (1:ℝ) else 0 := by
          refine sum_congr rfl fun x hx => ?_
          rcases hg i x (mem_inter.mp hx).1 with h|h <;> simp [h]
        _ = _ := by
          rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
          congr 2
          ext x
          simp [and_assoc,and_comm,and_left_comm]
    rw [← e]
    exact hv i
  rw [sum_comm,Fin.sum_univ_castSucc,Fin.sum_univ_three]
  simp only [← mul_sum]
  rw [show Fin.last 3 = (3 : Fin 4) by rfl]
  linarith only [(hv 0).1,(hv 1).1,(hv 2).1,h4]


end DenseQ
