import Conjectures.CenterManuscripts.PlaneAbsoluteDecision
import Conjectures.CenterManuscripts.PlaneHighDecision.Equations

open Conjectures.CenterManuscripts.PlaneHighAux

theorem Conjectures.CenterManuscripts.PlaneHighDecision : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; ∃ f : List (ℤ × ℕ × ℕ) → Bool, Computable f ∧ ∀ l, (f l = true ↔ high l)) := by
  classical
  intro poly Z high
  clear Z
  obtain ⟨b, hb, hs⟩ := Code.decision
  refine decide_of_checks Conjectures.CenterManuscripts.PlaneAbsoluteDecision
    (fun p => !(b p.1)) (fun p => b p.1) (Primrec.not.to_comp.comp (hb.comp Computable.fst))
    (hb.comp Computable.fst) ?_ ?_ positive_complete
  · intro l ha
    rw [dichotomy l ha, ← bounded_iff l ha, ← hs]
    simp
  · intro l ha
    rw [← bounded_iff l ha, ← hs]
    simp
