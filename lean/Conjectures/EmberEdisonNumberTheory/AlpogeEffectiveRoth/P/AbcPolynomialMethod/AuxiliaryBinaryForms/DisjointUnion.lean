import Mathlib

open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.ChartVanishingPolynomial

def valuationIdentity_5 (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j
def logHeightLeFinrank_3 (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def matrixIdentity_3 (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))
def disjointUnionImpl (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ∑' α : Fin m → ℕ, matrixIdentity_3 p m T ^ valuationIdentity_5 p α
def expLog_2 (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def ParWidthFactorialBoundTestData (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * expLog_2 m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

def DisjointUnionHarmonicCondition : Prop := ∀ (p m : ℕ) (T : ℝ), 2 ≤ p → 0 < T → disjointUnionImpl p m T ≠ 0 ∧ disjointUnionImpl p m T ≠ ⊤ ∧ ∃ μ : ℝ, 0 ≤ μ ∧
  p ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ ∧
  ∑' α : Fin m → ℕ, (logHeightLeFinrank_3 p α : ℝ≥0∞) * matrixIdentity_3 p m T ^ valuationIdentity_5 p α = ENNReal.ofReal μ * disjointUnionImpl p m T

def MatrixIdentityValuationIdentity : Prop := ∀ (p m g : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α : Fin m → ℕ, (if g < logHeightLeFinrank_3 p α then matrixIdentity_3 p m T ^ valuationIdentity_5 p α else 0) ≤ m * matrixIdentity_3 p m T ^ g * disjointUnionImpl p m T

def MatrixIdentityValuationIdentity_3 : Prop := ∀ (p m D i : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < logHeightLeFinrank_3 p x.2.2 then matrixIdentity_3 p m T ^ valuationIdentity_5 p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * expLog_2 m D i T) * disjointUnionImpl p m T

abbrev PlaceCarrier (p m N : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + logHeightLeFinrank_3 p x.2.1 + logHeightLeFinrank_3 p x.2.2 ≤ N * p ^ m}
abbrev SubmoduleCondition (p m D i : ℕ) : Type := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + logHeightLeFinrank_3 p x.2.1 < (D + i) * p ^ m}
abbrev ArithmeticCardConditionCarrier (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < logHeightLeFinrank_3 p x.2.1}

def MatrixIdentityValuationIdentity_2 : Prop := ∀ (q p m D i N : ℕ) (T : ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → ParWidthFactorialBoundTestData q m D i N T →
  q * (∑' x : SubmoduleCondition p m D i, matrixIdentity_3 p m T ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) +
      ∑' x : ArithmeticCardConditionCarrier p m D i, matrixIdentity_3 p m T ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2)) <
    ∑' x : PlaceCarrier p m N, matrixIdentity_3 p m T ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2)

def LogCondition_15 : Prop := ∀ h t : ℕ, 5 ≤ t →
  ParWidthFactorialBoundTestData 3 (2 ^ h) (4 * t * (h + 3)) t (8 * t * (h + 3) + 17 * t) (4 * t / Real.log 2)

def ArithmeticCardConditionCondition_2 : Prop := MatrixIdentityValuationIdentity → MatrixIdentityValuationIdentity_3
def ArithmeticCardConditionCondition : Prop := DisjointUnionHarmonicCondition → MatrixIdentityValuationIdentity_3 → MatrixIdentityValuationIdentity_2

end Arithmetic.ChartVanishingPolynomial
