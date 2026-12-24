import Mathlib
import Conjectures.CenterManuscripts.PlaneRationalityDecision.Bridge

theorem Conjectures.CenterManuscripts.PlaneRationalityDecision : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); ∃ b : List (ℤ × ℕ × ℕ) → Bool, Computable b ∧ ∀ l, absq l → (b l = true ↔ par l)) := by
  intro poly Z absq K par
  obtain ⟨b,hb,h⟩ := RatPlaneA.decide_narrow
  exact ⟨b,hb,fun l ha => (h l).trans (RatPlaneA.criterion l ha)⟩
