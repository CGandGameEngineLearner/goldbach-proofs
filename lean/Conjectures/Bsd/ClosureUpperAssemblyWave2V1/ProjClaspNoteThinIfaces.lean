import Mathlib

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure signature-only interfaces for `Assembly/{Projection,Clasp,Note,Thin}.lean`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero global instances, and zero proof bodies declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAssemblyWave2V1.ProjClaspNoteThin

/-- Public task 9 (`Assembly/Projection.lean`): `Projected` equivariant action
closure under identity, composition, and inverse on silhouette predicates. -/
def A2ProjectedAct : Prop :=
  ∀ (G X : Type*) [Group G] [MulAction G X] (Sil : X → Prop)
    (hinv : ∀ (g : G) (x : X), Sil x → Sil (g • x))
    (g₁ g₂ : G) (x : X),
    Sil x →
    Sil ((1 : G) • x) ∧ Sil ((g₁ * g₂) • x) ∧ Sil (g₁⁻¹ • x)

/-- Real-valued lattice clasp (`Assembly/Clasp.lean`). -/
def claspR (k a b : ℝ) : ℝ := max (a - k) (min b (a + k))

/-- Public task 10 (`Assembly/Clasp.lean`): `claspR` sandwich `a - k ≤ claspR ≤ a + k`,
fixed-point property when `|b - a| ≤ k`, and shift equivariance. -/
def A2ClaspNudge : Prop :=
  ∀ (k a b t : ℝ), 0 ≤ k →
    a - k ≤ claspR k a b ∧
    claspR k a b ≤ a + k ∧
    |claspR k a b - a| ≤ k ∧
    (|b - a| ≤ k → claspR k a b = b) ∧
    claspR k (a + t) (b + t) = claspR k a b + t

/-- Public task 11 (`Assembly/Note.lean`): `turnD` quadratic scaling sandwich
`2(x - y)^2 - 4|x - y|^3 ε ≤ turnD / ε^2 ≤ 2(x - y)^2` and `sqrt 2 * |a - b|` identity. -/
def A2NoteScaleBounds : Prop :=
  (∀ (turn x y ε : ℝ), 0 < ε →
    2 * (x * ε - y * ε) ^ 2 - 4 * |x * ε - y * ε| ^ 3 ≤ turn →
    turn ≤ 2 * (x * ε - y * ε) ^ 2 →
    2 * (x - y) ^ 2 - 4 * |x - y| ^ 3 * ε ≤ turn / ε ^ 2 ∧
    turn / ε ^ 2 ≤ 2 * (x - y) ^ 2) ∧
  (∀ (a b : ℝ), Real.sqrt (2 * (a - b) ^ 2) = Real.sqrt 2 * |a - b|)

/-- Public task 12 (`Assembly/Thin.lean`): `Clear.valid` box restriction
monotonicity and `Clear.trade` steering bound. -/
def A2ThinClearTrade : Prop :=
  ∀ (box b : ℝ) (Floor : ℝ → Prop) (k e price floorVal : ℝ),
    0 < k → 0 < e → 0 ≤ b → 0 ≤ floorVal →
    box ≤ b →
    (∀ x, x ≤ 2 * b → Floor x) →
    price ≤ 2 * k * (e / (2 * k + 1)) - floorVal →
    Floor box ∧ price ≤ e ∧ 0 < e / (2 * k + 1)

end Conjectures.Bsd.UpperAssemblyWave2V1.ProjClaspNoteThin
