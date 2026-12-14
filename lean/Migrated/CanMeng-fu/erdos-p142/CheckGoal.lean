import Conjectures.Erdos.P142

theorem auditErdos142 : (
letI := Classical.propDecidable;
let APFree (B : Finset ℕ) (k : ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ B;
let r (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b ≤ N) ∧ APFree B k ∧ B.card = m};
∀ k : ℕ, 1 < k →
  Asymptotics.IsLittleO Filter.atTop (fun N : ℕ => (r k N : ℝ)) (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ))
) := Conjectures.Erdos.P142

#print axioms auditErdos142
#print axioms Conjectures.Erdos.P142
#print axioms OAI.Erdos3.manuscriptQuantitativeDensityTheorem
#print axioms OAI.Erdos3.manuscriptReciprocalProgressionTheorem
