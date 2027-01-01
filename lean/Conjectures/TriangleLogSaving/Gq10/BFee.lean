import Conjectures.TriangleLogSaving.Gr05.Bank

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Fee with its original credits.
-- Uses our Gr05 Bank cost estimate, based on kamyururi's Gu01 and Gf05.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineD
open Crown

theorem fee {N k : ℕ} (h : Bank N k) (P : Finset ℕ) (hp : P ⊆ (Y N).primesLE) :
    (∏ p ∈ P, (1+2*(130/(p:ℝ)))) ≤ level N ^ 260 := by
  calc
    _ ≤ ∏ p ∈ P, (1+2/(p:ℝ))^130 := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
      have he := one_add_mul_le_pow (show (-2:ℝ) ≤ 2/p by linarith [show (0:ℝ) ≤ 2/p by positivity]) 130
      push_cast at he
      rw [show 2*(130/(p:ℝ)) = 130*(2/p) by ring]
      exact he
    _ = costT P ^ 130 := prod_pow _ _ _
    _ ≤ (level N ^ 2) ^ 130 :=
      pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity) (h.cost P hp) _
    _ = _ := by rw [← pow_mul]
end EngineD
