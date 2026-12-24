import Mathlib
import Conjectures.CenterManuscripts.SubringDenominatorDepth
import Conjectures.CenterManuscripts.SubringDualSeparation
import Conjectures.CenterManuscripts.SubringLatticeDecision
import Conjectures.CenterManuscripts.SubringMonomialTable
import Conjectures.CenterManuscripts.SubringNormalizationFromLattice

theorem Conjectures.CenterManuscripts.SubringNormalizationTest : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); ∃ f : A × B × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ x : A, ∃ b ∈ f (l,s,x), (b = true ↔ val a x ∈ O a s)) := by
  classical
  intro A P pol valid val Z B T S R O
  exact Conjectures.CenterManuscripts.SubringNormalizationFromLattice
    Conjectures.CenterManuscripts.SubringDenominatorDepth
    (Conjectures.CenterManuscripts.SubringLatticeDecision
      Conjectures.CenterManuscripts.SubringDualSeparation)
    Conjectures.CenterManuscripts.SubringMonomialTable
