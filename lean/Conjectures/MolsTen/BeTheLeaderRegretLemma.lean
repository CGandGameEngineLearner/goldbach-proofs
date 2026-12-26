import Mathlib

theorem Conjectures.MolsTen.BeTheLeaderRegretLemma : ∀ (n T : ℕ) (l : ℕ → Fin n → ℝ) (x : ℕ → Fin n) (y : Fin n), (∀ t z, ∑ s ∈ Finset.range t, l s (x t) ≤ ∑ s ∈ Finset.range t, l s z) → ∑ t ∈ Finset.range T, l t (x (t + 1)) ≤ ∑ t ∈ Finset.range T, l t y := by
  intro n T l x y hmin
  have hterm : ∀ t, l t (x (t + 1))
      ≤ (∑ s ∈ Finset.range (t + 1), l s (x (t + 1)))
        - (∑ s ∈ Finset.range t, l s (x t)) := by
    intro t
    have h1 := hmin t (x (t + 1))
    have h2 : ∑ s ∈ Finset.range (t + 1), l s (x (t + 1))
        = (∑ s ∈ Finset.range t, l s (x (t + 1))) + l t (x (t + 1)) :=
      Finset.sum_range_succ _ _
    linarith
  calc ∑ t ∈ Finset.range T, l t (x (t + 1))
      ≤ ∑ t ∈ Finset.range T,
          ((∑ s ∈ Finset.range (t + 1), l s (x (t + 1)))
            - (∑ s ∈ Finset.range t, l s (x t))) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = (∑ s ∈ Finset.range T, l s (x T))
          - (∑ s ∈ Finset.range 0, l s (x 0)) :=
        Finset.sum_range_sub (fun t => ∑ s ∈ Finset.range t, l s (x t)) T
    _ ≤ ∑ t ∈ Finset.range T, l t y := by
        simpa using hmin T y
