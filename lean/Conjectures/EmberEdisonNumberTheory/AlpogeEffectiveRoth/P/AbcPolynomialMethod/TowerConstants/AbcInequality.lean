import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcStatements.Tower

section

namespace AbcStatement

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

def LogarithmicRadicalBound : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c - Real.log (naturalRadical (a * b * c)) ≤ 12 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 78)

def ExplicitRelativeAbc : Prop := ∀ d t : ℕ, RelativeInequalityAt d (1 / (t + 1)) (tower 2 (2500 * 2 ^ d * (t + 2)) : ℕ)

end AbcStatement
