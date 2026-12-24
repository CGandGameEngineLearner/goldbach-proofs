import Mathlib
import Conjectures.CenterManuscripts.FieldPrimeNonsquare.Assemble

theorem Conjectures.CenterManuscripts.FieldPrimeNonsquare : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A → ℕ, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → (f l).Prime ∧ ¬ IsSquare (f l : K)) := by
  exact ⟨FieldBound.answer, FieldBound.computable_answer, fun K _ _ a l h => FieldBound.choose_prime a l h⟩
