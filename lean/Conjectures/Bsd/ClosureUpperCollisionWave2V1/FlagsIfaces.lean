import Mathlib

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure signature-only interfaces for `OAI/NumberTheory/RankCircuits/Collision/{ClipSeen, Baton, Toggle, Hears}`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero global instances, and zero proof bodies declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperCollisionWave2V1.Flags

/-- Symmetric clipping function (`max (-b) (min b v)`). -/
def clip (b v : ℝ) : ℝ := max (-b) (min b v)

/-- Public task 4 (`Collision/ClipSeen`):
`signed_clip` equivariance, `min`/`max` order identities, `clip` 1-Lipschitz stability,
and translation distance bound `nd_translate`. -/
def CollClipSeen : Prop :=
  (∀ (s b v : ℝ), 0 ≤ b → clip (|s| * b) (s * v) = s * clip b v) ∧
  (∀ (b v : ℝ), 0 ≤ b → clip b v = min (max v (-b)) b) ∧
  (∀ (b v₁ v₂ : ℝ), 0 ≤ b → |clip b v₁ - clip b v₂| ≤ |v₁ - v₂|) ∧
  (∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x u : E) (a b : ℝ), ‖u‖ ≤ 1 → ‖(x + a • u) - (x + b • u)‖ ≤ |a - b|)

/-- Paired lane involution (`Collision/Baton`). -/
def pairPerm {N : ℕ} (b : Bool) : Equiv.Perm (Fin N × Bool) :=
  Function.Involutive.toPerm (fun i => (i.1, b ^^ i.2)) (by rintro ⟨a, x⟩; cases b <;> cases x <;> rfl)

/-- Public task 5 (`Collision/Baton` + `Collision/Toggle`):
`pairPerm` involution & group-order-2 laws, homomorphism-pushed `toggle` involution,
and `pass_rev` reindexing symmetry for arbitrary `N : ℕ`. -/
def CollBatonToggle : Prop :=
  (∀ (N : ℕ) (b : Bool), pairPerm (N := N) b * pairPerm (N := N) b = 1) ∧
  (∀ (N : ℕ) (b : Bool), (pairPerm (N := N) b)⁻¹ = pairPerm (N := N) b) ∧
  (∀ (N : ℕ), pairPerm (N := N) false = 1) ∧
  (∀ (N : ℕ) (b₁ b₂ : Bool),
    pairPerm (N := N) b₁ * pairPerm (N := N) b₂ = pairPerm (N := N) (b₁ ^^ b₂)) ∧
  (∀ {N : ℕ} {G : Type*} [Group G] (rot : Equiv.Perm (Fin N × Bool) →* G) (b : Bool),
    rot (pairPerm b) * rot (pairPerm b) = 1 ∧ (rot (pairPerm b))⁻¹ = rot (pairPerm b)) ∧
  (∀ {N : ℕ} {α : Type*} (b : Bool) (i j : Fin N × Bool) (f : Fin N × Bool → α),
    (j = pairPerm b i ↔ i = pairPerm b j) ∧ (j = pairPerm b i → f j = f (pairPerm b i)))

/-- Public task 6 (`Collision/Hears`):
abstract `Hears` leakage-bound algebra (`via`, `weaken`, `zero`, `add`, `sup`, `inf`,
`shift`, `scale`, `seg`, `plus`, `trans`, `order`, `const`, `smul`). -/
def CollHearsAlgebra : Prop :=
  ∀ {F : Type*} [Lattice F] [AddCommMonoid F]
    (leak : F → F → ℝ) (shift : ℝ → F → F) (scale : ℝ → F → F)
    (seg : ℝ → F → F → F) (ε δ : ℝ),
    0 ≤ ε → ε ≤ δ →
    (∀ X Y, 0 ≤ leak X Y) →
    (∀ X Y, X ≤ Y → leak X Y = 0) →
    (∀ X Z Y T, leak (X + Z) (Y + T) ≤ leak X Y + leak Z T) →
    (∀ X Z Y T, leak (X ⊔ Z) (Y ⊔ T) + leak (X ⊓ Z) (Y ⊓ T) ≤ leak X Y + leak Z T) →
    (∀ a X Y, leak (shift a X) (shift a Y) = leak X Y) →
    (∀ a X Y, leak (scale a X) (scale a Y) = |a| * leak X Y) →
    (∀ a X Z, seg a X Z = scale a X + scale (1 - a) Z) →
    ((∀ X Y, leak X Y = 0 → leak X Y ≤ ε) ∧
     (∀ X Y, leak X Y ≤ ε → leak X Y ≤ δ) ∧
     (∀ X Z Y T, leak X Y ≤ ε → leak Z T ≤ ε → leak (X + Z) (Y + T) ≤ 2 * ε) ∧
     (∀ X Z Y T, leak X Y ≤ ε → leak Z T ≤ ε → leak (X ⊔ Z) (Y ⊔ T) ≤ 2 * ε) ∧
     (∀ X Z Y T, leak X Y ≤ ε → leak Z T ≤ ε → leak (X ⊓ Z) (Y ⊓ T) ≤ 2 * ε) ∧
     (∀ a X Y, leak X Y ≤ ε → leak (shift a X) (shift a Y) ≤ ε) ∧
     (∀ a X Y, |a| ≤ 1 → leak X Y ≤ ε → leak (scale a X) (scale a Y) ≤ ε) ∧
     (∀ a X Z Y T, 0 ≤ a → a ≤ 1 → leak X Y ≤ ε → leak Z T ≤ ε →
       leak (seg a X Z) (seg a Y T) ≤ ε))

end Conjectures.Bsd.UpperCollisionWave2V1.Flags
