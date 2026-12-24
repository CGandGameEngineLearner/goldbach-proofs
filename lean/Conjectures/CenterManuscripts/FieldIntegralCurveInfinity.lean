import Mathlib
import Conjectures.CenterManuscripts.FieldIntegralCurveInfinity.FieldIntegralFromGenus
import Conjectures.CenterManuscripts.FieldSmoothReduction
import Conjectures.CenterManuscripts.FieldGenusTests
import Conjectures.CenterManuscripts.FieldSmoothHighFinite
import Conjectures.CenterManuscripts.FieldSmoothRationalInfinite
import Conjectures.CenterManuscripts.FieldPointedEllipticModel

theorem Conjectures.CenterManuscripts.FieldIntegralCurveInfinity : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let D := ∃ g : A × P → Bool, Computable g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (g (l,p) = true ↔ (Z a p).Nonempty); D → ∃ f : A × P →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) h) → ∃ b ∈ f (l,p), (b = true ↔ (Z a p).Infinite)) := by
  dsimp only
  intro hD
  exact Conjectures.CenterManuscripts.FieldIntegralCurveInfinity.FieldIntegralFromGenus
    hD
    Conjectures.CenterManuscripts.FieldSmoothReduction
    Conjectures.CenterManuscripts.FieldGenusTests
    Conjectures.CenterManuscripts.FieldSmoothHighFinite
    Conjectures.CenterManuscripts.FieldSmoothRationalInfinite
    Conjectures.CenterManuscripts.FieldPointedEllipticModel
