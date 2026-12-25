import Mathlib

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure signature-only interfaces for `OAI/NumberTheory/RankCircuits/Collision/Dye/{Bit, Approx, LeakRefund}`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero global instances, and zero proof bodies declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperCollisionWave2V1.Dye

/-- Quadratic-root Galois sign bit (`Collision/Dye/Bit`). -/
def signBit {K : Type*} [Neg K] [DecidableEq K] (r : K) {G : Type*} [Monoid G] [MulAction G K] (σ : G) : Bool :=
  decide (σ • r ≠ r)

/-- Public task 1 (`Collision/Dye/Bit`):
odd-prime unit norm of `2` in `ℚ_[p]` and full sign-bit algebra
(`action`, `unique`, `mul` = `xor`, `one`, `pow`, and vanishing on inertia elements). -/
def CollDyeBit : Prop :=
  (∀ (p : ℕ) [Fact (Nat.Prime p)], 2 < p → ‖(2 : ℚ_[p])‖ = 1) ∧
  (∀ {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {G : Type*} [Group G] [MulSemiringAction G K] (r : K),
    r ≠ 0 → (∀ σ : G, σ • r = r ∨ σ • r = -r) →
    (∀ σ : G, σ • r = if signBit r σ then -r else r) ∧
    (∀ (σ : G) (b : Bool), signBit r σ = b ↔ σ • r = if b then -r else r) ∧
    (∀ σ τ : G, signBit r (σ * τ) = xor (signBit r σ) (signBit r τ)) ∧
    signBit r (1 : G) = false ∧
    (∀ (σ : G) (n : ℕ), signBit r (σ ^ n) = (signBit r σ && n % 2 == 1))) ∧
  (∀ {K : Type*} [Field K] [DecidableEq K] {G : Type*} [Group G] [MulSemiringAction G K]
    {p : ℕ} [Fact (Nat.Prime p)] (v : K →+* ℚ_[p]) (r : K) (σ : G),
    2 < p → ‖v r‖ = 1 → (σ • r = r ∨ σ • r = -r) →
    (∀ x : K, ‖v x‖ ≤ 1 → ‖v (σ • x) - v x‖ < 1) →
    decide (σ • r ≠ r) = false)

/-- Public task 2 (`Collision/Dye/Approx`):
ultrametric square-root closeness, integrality of square roots, archimedean house bound,
and Hensel-lifting letter approximation bound from `p^e ∣ a^2 * d - 1`. -/
def CollDyeApprox : Prop :=
  (∀ (p : ℕ) [Fact (Nat.Prime p)] (x : ℚ_[p]) (d : ℝ),
    2 < p → ‖1 - x ^ 2‖ ≤ d → ‖1 - x‖ ≤ d ∨ ‖1 - (-x)‖ ≤ d) ∧
  (∀ {K : Type*} [Field K] (r : K) (d : ℤ),
    r ^ 2 = (d : K) → IsIntegral ℤ r) ∧
  (∀ {K : Type*} [Field K] (r : K) (d : ℤ) (σ : K →+* ℂ),
    r ^ 2 = (d : K) → ‖σ r‖ ≤ Real.exp (|(d : ℝ)| + 1)) ∧
  (∀ {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {G : Type*} [Group G] [MulSemiringAction G K]
    (p : ℕ) [Fact (Nat.Prime p)] (e : ℕ) (d a : ℤ) (r : K),
    2 < p → 0 ≤ a → a < (p : ℤ) ^ e → (p : ℤ) ^ e ∣ a ^ 2 * d - 1 →
    r ^ 2 = (d : K) → (∀ σ : G, σ • r = r ∨ σ • r = -r) →
    ∃ c : K, IsIntegral ℤ c ∧
      (∀ τ : K →+* ℂ, ‖τ c‖ ≤ Real.exp (e * Real.log (p : ℝ) + (|(d : ℝ)| + 1))) ∧
      ∀ v : K →+* ℚ_[p], ∃ b : K, (b = c ∨ b = -c) ∧
        ∀ σ : G,
          ‖v (σ • ((if signBit r σ then (-1 : K) else 1) - b))‖ ≤ ‖((p : ℚ_[p]) ^ e)‖)

/-- Public task 3 (`Collision/Dye/LeakRefund`):
abstract modular leak-refund inequality controlling cold leakage via rebate deficit
and a thick `rollIm` collar bound. -/
def CollDyeLeakRefund : Prop :=
  ∀ {L : Type*} [SemilatticeSup L]
    (dim : L → ℝ) (leak : L → L → ℝ)
    (V fU gU fP gP D : L) (r bar refund : ℝ),
    0 ≤ r → r ≤ bar →
    (∀ A B, A ≤ B → dim A ≤ dim B) →
    (∀ A B, leak A B = dim (A ⊔ B) - dim B) →
    (∀ A B C, leak A C ≤ leak A B + leak B C) →
    (∀ A B C, A ≤ B → leak A C ≤ leak B C) →
    (∀ T, leak T D = r * dim T) →
    fU ≤ gU ⊔ D →
    fP = fU ⊔ V →
    gP ≤ gU ⊔ V →
    fP ≤ gP ⊔ D →
    refund = leak fP gP →
    r * leak fU V ≤ refund + r * leak gU V

end Conjectures.Bsd.UpperCollisionWave2V1.Dye
