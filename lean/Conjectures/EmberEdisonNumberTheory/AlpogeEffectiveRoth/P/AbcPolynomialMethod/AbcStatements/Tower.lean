import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

def NaturalAbcWithCoarseTower : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 10 (2 ^ 15 * (n + 2)) : ℕ)

def RelativeAbcWithCoarseTower : Prop := ∀ d n : ℕ, RelativeInequalityAt d (1 / (n + 1)) (tower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end AbcStatement
