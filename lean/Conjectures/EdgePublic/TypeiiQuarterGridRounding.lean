import Mathlib

theorem Conjectures.EdgePublic.TypeiiQuarterGridRounding : (by
  classical
  exact (∀ (n : ℕ) (L : ℝ), (n : ℝ)-1/2 ≤ L →
  let x := fun j : Fin n => (j.val : ℝ)+1/4
  (∀ j, 0 ≤ x j ∧ x j < L) ∧
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ L →
    ∀ c : ℕ, b-a ≤ c →
      ((Finset.univ : Finset (Fin n)).filter (fun j => a ≤ x j ∧ x j < b)).card ≤ c)) := by
  intro n L hL x
  constructor
  · intro j
    have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    dsimp [x]
    constructor
    · positivity
    · linarith
  intro a b _ _ _ c hc
  let S := Finset.univ.filter (fun j : Fin n => a ≤ x j ∧ x j < b)
  change S.card ≤ c
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm : a ≤ x m := (Finset.mem_filter.mp (S.min'_mem hS)).2.1
    rw [← Finset.card_range c]
    apply Finset.card_le_card_of_injOn (fun j : Fin n => j.val - m.val)
    · intro j hj
      have hjb : x j < b := (Finset.mem_filter.mp hj).2.2
      have hlt : j.val < m.val + c := by
        dsimp [x] at hm hjb
        exact_mod_cast (show (j.val : ℝ) < (m.val : ℝ) + c by linarith)
      have hle : m.val ≤ j.val := S.min'_le j hj
      apply Finset.mem_range.mpr
      change j.val - m.val < c
      omega
    · intro i hi j hj heq
      have hi' : m.val ≤ i.val := S.min'_le i hi
      have hj' : m.val ≤ j.val := S.min'_le j hj
      change i.val - m.val = j.val - m.val at heq
      exact Fin.ext (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _
