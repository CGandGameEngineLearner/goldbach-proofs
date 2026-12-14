import Mathlib
import ResearchSupport.Defs

def originalGoal142 : Prop := (
letI := Classical.propDecidable;
let APFree (B : Finset ℕ) (k : ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ B;
let r (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b ≤ N) ∧ APFree B k ∧ B.card = m};
∀ k : ℕ, 1 < k →
  Asymptotics.IsLittleO Filter.atTop (fun N : ℕ => (r k N : ℝ)) (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ))
)
