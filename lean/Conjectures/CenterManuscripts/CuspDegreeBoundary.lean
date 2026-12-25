import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Final

theorem Conjectures.CenterManuscripts.CuspDegreeBoundary : (by
  classical
  exact let sol := fun (e : ℕ) (x y : RatFunc ℚ) => let X := 31 + 219*x; let Y := 166 + 219*y; Y^2 = X^2*Y + 2*3^(12*(e+1))*X^3; ∃ A : Subalgebra ℤ (RatFunc ℚ), A.FG ∧ (∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q ∈ A ↔ ∃ z : ℤ, q = z) ∧ (∀ f : MvPolynomial (Fin 2) ℤ, f.totalDegree ≤ 2 → ((∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ MvPolynomial.aeval ![x,y] f = 0) ↔ ∃ u v : ℤ, MvPolynomial.eval ![u,v] f = 0)) ∧ (let W := fun e => ∃ x y : RatFunc ℚ, x ∈ A ∧ y ∈ A ∧ sol e x y; REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W))) :=
  CDB.final
