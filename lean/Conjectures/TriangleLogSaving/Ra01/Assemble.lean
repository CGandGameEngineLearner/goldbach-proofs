import Conjectures.TriangleLogSaving.Ra01.Translate

namespace RAOne.LB.Rule
noncomputable section
open Finset Table Ra05Graph Ra05Data Real
variable {n k m s : ℕ}

lemma sum_fibers (G : Fin n → Fin n → Bool) (z : Fin n) (hn : k+m = n)
    (u : Ports k s ≃ Fin m) (R : Rule ℝ k m s) (p : ℝ)
    (sym : ∀ i j, G i j = G j i)
    (hp : 3*k ≤ n)
    (h : ∀ E : Fin k → Fin m → Bool, m.factorial * (p * R.boardScore E) ≤
      ((solutions (board u E)).card : ℝ)) :
    k.factorial * (m.factorial * (p * ∑ C ∈ eligible z k, R.graphScore G C)) ≤
      ((canonGoodPerms G k hp).card : ℝ) := by
  rw [card_paths G u hp hn, Nat.cast_sum]
  have hs : eligible z k ⊆ parts n k := fun _ hc => mem_parts.mpr (mem_eligible.mp hc).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _))
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun C hC => lower_fiber G u hn (mem_eligible.mp hC).2 ?_
  intro c f
  have hc := h (grid G c f)
  rwa [grid_eq _ _ _ _ sym,grid_board] at hc

theorem certify (M : List ℕ) (z : Fin n)
    (u : Ports k s ≃ Fin m) (R : Rule ℚ k m s) {O I b : ℕ} {p y : ℚ} {μ : ℝ}
    (hn : k+m = n) (hk : 1 ≤ k)
    (hb : (n-1).choose k * (n*n) * (1+k+k^2) < base)
    (irr : ∀ i, gFn M n i i = false) (sym : ∀ i j, gFn M n i j = gFn M n j i)
    (ho : sweep M n k z.val true n = O) (hi : sweep M n k z.val false n = I)
    (hc : R.totalQ O I = y) (hy : 0 ≤ y) (he : (p:ℝ) ≤ exp (-(μ+2)))
    (hr : (n.factorial:ℚ) ≤ b * (k.factorial * (m.factorial * (p*y))))
    (h : ∀ E : Fin k → Fin m → Bool, m.factorial * (exp (-(μ+2)) * R.toReal.boardScore E) ≤
      ((solutions (board u E)).card : ℝ))
    (hp : 3*k ≤ n) : n.factorial ≤ b * (canonGoodPerms (gFn M n) k hp).card := by
  have h1 := graph_total M z hk (by omega : n-k=m) hb irr sym R ho hi
  rw [hc] at h1
  have h2 := sum_fibers _ z hn u R.toReal _ sym hp h
  rw [← h1] at h2
  have h3 : (n.factorial:ℝ) ≤ b * (k.factorial * (m.factorial * ((p:ℝ)*(y:ℝ)))) := by
    exact_mod_cast hr
  have h4 := mul_le_mul_of_nonneg_right he (by exact_mod_cast hy : (0:ℝ) ≤ y)
  have h5 := h3.trans (mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)) h2)
      (by positivity))
  exact_mod_cast h5

end
end RAOne.LB.Rule
