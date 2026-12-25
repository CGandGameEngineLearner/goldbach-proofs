import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition

section

namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth

def explicitBoundsRothTheorem (S N : ℕ) : ℕ := (N + S + 4) ^ (2 * S + 2)

def arithmeticRoth_53 (n d t : ℕ) : ℕ := explicitBoundsRothTheorem (2 * (n - 1)) (arithmeticRoth_13 n d t) + arithmeticRoth_12 n d t + 4 * n

def arithmeticRoth_30 (n d t : ℕ) : ℕ := 6 * arithmeticRoth_53 n d t + arithmeticRoth_13 n d t + 8 * (d + 2)

def arithmeticRoth_62 (B : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  arithmeticRoth_20 (arithmeticRoth_10 (B (arithmeticRoth_30 n d t)) (B (arithmeticRoth_30 n d t)) (arithmeticRoth_30 n d t)) d

def AdmCondition (k : ℕ → ℕ → ℕ → ℕ) (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, ArithmeticRothCondition_8 n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      MvPolynomialLogCondition n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

end ExplicitBounds.RothTheorem
