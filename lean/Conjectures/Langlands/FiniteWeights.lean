import Mathlib

theorem Conjectures.Langlands.FiniteWeights : (by
  classical
  exact ∀ (n : ℕ) (w : Fin n → ℂ) (N : Matrix (Fin n) (Fin n) ℂ) (q : ℂ), ‖q‖ < 1 → (∀ i, w i ≠ 0) → (∀ i j, N i j ≠ 0 → w i = q*w j) → IsNilpotent N) := by
  -- EDGE 02-local-parameters, finite Frobenius weights: each nonzero
  -- monodromy entry strictly decreases weight norm along the chain.
  classical
  intro n w N q hq hw hN
  let L (j : Fin n) := Finset.univ.filter (fun a => ‖w a‖ < ‖w j‖)
  have key : ∀ k : ℕ, ∀ i j, (N^k) i j ≠ 0 → k ≤ (L j).card := by
    intro k
    induction k with
    | zero => exact fun _ _ _ => Nat.zero_le _
    | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have he := hN a j (right_ne_zero_of_mul ha)
      have lt : ‖w a‖ < ‖w j‖ := by
        rw [he, norm_mul]
        exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (hw j)) hq
      have hs : L a ⊂ L j := by
        refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx).2 lt⟩, ?_⟩
        intro sub
        have hself := (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, lt⟩))).2
        exact lt_irrefl _ hself
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih i a (left_ne_zero_of_mul ha)) (Finset.card_lt_card hs))
  refine ⟨n+1, ?_⟩
  ext i j
  rw [Matrix.zero_apply]
  by_contra h
  have hl := key (n+1) i j h
  have hu : (L j).card ≤ n := by simpa using (Finset.card_le_univ (L j))
  omega
