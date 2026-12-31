import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiBoxAssembly
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from BfiBoxAssembly in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped BigOperators Classical

noncomputable section

def BoxMotion (P_k : ℕ → ℕ → Prop) (ε A_box B_L : ℝ) : Prop :=
  ∃ X₀ : ℝ, Real.exp 2000 ≤ X₀ ∧
    ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
      ∀ (a : ℤ), a ≠ 0 → (a.natAbs:ℝ) ≤ (X:ℝ)^(1+ε/10000) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
        1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
        1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
        (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
        (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
        (X : ℝ) ^ (1 - ε / 10000) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
        M₂ * K₂ ≤ X →
        1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
        1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
        (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
        (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((14 : ℝ) / 25 - ε + ε / 10) / (K₁ : ℝ) →
        (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
        ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((14 : ℝ) / 25 - ε) →
        ∀ (α β : ℕ → ℂ) (γd γr : ℕ → ℝ),
          (∀ m, m ∉ Finset.Icc M₁ M₂ → α m = 0) →
          (∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
          (∀ k, k ∉ Finset.Icc K₁ K₂ → β k = 0) →
          (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
          (∀ k, ¬ P_k X k → β k = 0) →
          (∀ k, k ∣ a.natAbs → β k = 0) →
          HasLogSW K₁ ((Real.log (X : ℝ)) ^ B_L) β →
          (∀ d, |γd d| ≤ 1) → (∀ r, |γr r| ≤ 1) →
          ‖∑ d ∈ (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
            ∑ r ∈ (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
              (γd d * γr r : ℂ) * boxCenteredErrZ a (d * r) M₁ M₂ K₁ K₂ α β‖ ≤
            (X : ℝ) / (Real.log (X : ℝ)) ^ A_box


def TypeMotion (P_k : ℕ → ℕ → Prop) (ε A B_L : ℝ) : Prop :=
  ∀ (b_bv : ℝ), 0 < b_bv →
    ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        X₀ ≤ x →
        let X : ℕ := ⌊x⌋₊
        let D₀ : ℝ := x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv
        ∀ (a : ℤ), a ≠ 0 → (a.natAbs:ℝ) ≤ (X:ℝ)^(1+ε/10000) →
        D₀ < Q → Q ≤ x ^ ((14 : ℝ) / 25 - ε) → IsWf Q w →
        ∀ (v : ℕ), ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5) →
        ∀ (M₁ M₂ K₁ K₂ : ℕ) (α β : ℕ → ℂ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 8 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 8 * K₁ →
          (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
          (K₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 10000) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₁ * K₁ ≤ X →
          (∀ m, m ∉ Finset.Icc M₁ M₂ → α m = 0) →
          (∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
          (∀ k, k ∉ Finset.Icc K₁ K₂ → β k = 0) →
          (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
          (∀ k, ¬ P_k X k → β k = 0) →
          (∀ k, k ∣ a.natAbs → β k = 0) →
          HasLogSW K₁ ((Real.log (X : ℝ)) ^ B_L) β →
          ‖∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
              (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)),
            (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α β)‖ ≤
          x / (Real.log x) ^ (A + 15)


def RawMotion (P_k : ℕ → ℕ → Prop) (ε A B_L : ℝ) : Prop :=
  ∀ (b_bv : ℝ), 0 < b_bv →
    ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        X₀ ≤ x →
        let X : ℕ := ⌊x⌋₊
        let D₀ : ℝ := x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv
        ∀ (a : ℤ), a ≠ 0 → (a.natAbs:ℝ) ≤ (X:ℝ)^(1+ε/10000) →
        D₀ < Q → Q ≤ x ^ ((14 : ℝ) / 25 - ε) → IsWf Q w →
        ∀ (v : ℕ), ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5) →
        ∀ (M₁ M₂ K₁ K₂ : ℕ) (α β : ℕ → ℂ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 8 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 8 * K₁ →
          (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
          (K₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 10000) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₁ * K₁ ≤ X →
          (∀ m, m ∉ Finset.Icc M₁ M₂ → α m = 0) →
          (∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
          (∀ k, k ∉ Finset.Icc K₁ K₂ → β k = 0) →
          (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
          (∀ k, ¬ P_k X k → β k = 0) →
          HasLogSW K₁ ((Real.log (X : ℝ)) ^ B_L) β →
          ‖∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
              (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)),
            (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α β)‖ ≤
          x / (Real.log x) ^ (A + 15)


end
end Bfi47
