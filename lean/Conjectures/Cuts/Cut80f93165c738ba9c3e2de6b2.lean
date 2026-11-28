import Mathlib

-- child 1 zh: 小 ε 情形（0 < ε ≤ 1）下的同一结论。
-- child 1 en: The same conclusion in the small-ε regime (0 < ε ≤ 1).
-- child 2 zh: 大 ε 情形（ε > 1）下的同一结论。
-- child 2 en: The same conclusion in the large-ε regime (ε > 1).

theorem Conjectures.Cuts.Cut80f93165c738ba9c3e2de6b2
    (h₁ : (by
      classical
      exact ∀ ε : ℝ, 0<ε → ε≤1 → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(H:ℝ)^(1-δ)))
    (h₂ : (by
      classical
      exact ∀ ε : ℝ, 1<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(H:ℝ)^(1-δ))) :
    (by
  classical
  exact ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(H:ℝ)^(1-δ)) := by
  intro ε hε
  by_cases hle : ε ≤ 1
  · exact h₁ ε hε hle
  · exact h₂ ε (lt_of_not_ge hle)
