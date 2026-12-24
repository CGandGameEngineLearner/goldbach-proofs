import Mathlib
import Conjectures.CenterManuscripts.UnitIntegralMultiple
import Conjectures.CenterManuscripts.UnitRationalSupportHeight
import Conjectures.CenterManuscripts.UnitHeightFromIntegerSupport
import Conjectures.CenterManuscripts.UnitHeightToAnnihilator
import Conjectures.CenterManuscripts.UnitBoundFromAnnihilators

theorem Conjectures.CenterManuscripts.UnitCodeBound : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let small := fun (n : ℕ) (v : A) => v.length ≤ n ∧ ∀ z ∈ v, z.num.natAbs ≤ n ∧ z.den ≤ n; ∃ B : A × A →. ℕ, Partrec B ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l b : A), valid a l → val a b ≠ 0 → IsIntegral ℤ (val a b) → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((val a b)^n*x⁻¹); ∃ n ∈ B (l,b), ∀ x : K, U x → U (1-x) → ∃ v : A, small n v ∧ val a v = x) := by
  exact Conjectures.CenterManuscripts.UnitBoundFromAnnihilators
    (Conjectures.CenterManuscripts.UnitHeightToAnnihilator
      (Conjectures.CenterManuscripts.UnitHeightFromIntegerSupport
        Conjectures.CenterManuscripts.UnitIntegralMultiple
        Conjectures.CenterManuscripts.UnitRationalSupportHeight))
