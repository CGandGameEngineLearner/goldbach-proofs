import Mathlib

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure signature-only interfaces for `OAI/NumberTheory/RankCircuits/Collision/{Dark, Hush, Venue, AllPay}`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero global instances, and zero proof bodies declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperCollisionWave2V1.Venue

/-- Public task 7 (`Collision/Dark`):
`Dark` two-sided leak-tolerance equivalence laws (`refl`, `symm`, `trans`, `weak`,
`sup`, `inf`, `add`, `iff_d₁`, `of_tr`, and `of_smul`). -/
def CollDarkEquiv : Prop :=
  ∀ {F : Type*} [Lattice F] [AddCommMonoid F]
    (ov : F → F → ℝ) (tr : F → ℝ) (ε : ℝ),
    0 ≤ ε →
    (∀ X, ov X X = 0) →
    (∀ X Y, 0 ≤ ov X Y) →
    (∀ X Y Z, ov X Z ≤ ov X Y + ov Y Z) →
    (∀ X Z Y T, ov (X + Z) (Y + T) ≤ ov X Y + ov Z T) →
    (∀ X Z Y T, ov (X ⊔ Z) (Y ⊔ T) + ov (X ⊓ Z) (Y ⊓ T) ≤ ov X Y + ov Z T) →
    (∀ X Y, ov X Y - ov Y X = tr X - tr Y) →
    let d₁ (X Y : F) : ℝ := ov X Y + ov Y X
    (∀ X, d₁ X X = 0) ∧
    (∀ X Y, d₁ X Y = d₁ Y X) ∧
    (∀ X Y, 0 ≤ d₁ X Y) ∧
    (∀ X Y Z, d₁ X Z ≤ d₁ X Y + d₁ Y Z) ∧
    (∀ X Y, (ov X Y ≤ ε ∧ ov Y X ≤ ε) ↔ (ov X Y ≤ ε ∧ ov Y X ≤ ε ∧ d₁ X Y ≤ 2 * ε)) ∧
    (∀ X Y, d₁ X Y ≤ ε → ov X Y ≤ ε ∧ ov Y X ≤ ε) ∧
    (∀ X Y, ov X Y ≤ ε → |tr X - tr Y| ≤ ε → d₁ X Y ≤ 3 * ε) ∧
    (∀ X Z Y T, d₁ X Y ≤ ε → d₁ Z T ≤ ε →
      d₁ (X + Z) (Y + T) ≤ 2 * ε ∧ d₁ (X ⊔ Z) (Y ⊔ T) ≤ 2 * ε ∧ d₁ (X ⊓ Z) (Y ⊓ T) ≤ 2 * ε)

/-- Public task 8 (`Collision/Hush`):
`away` vanishing outside a bounded window, integrated finite `hears_of_cut`,
and `tr_rat` trace proportionality from cut-level dimensional proportionality. -/
def CollHushIntegrate : Prop :=
  ∀ {ι : Type*} (s : Finset ι) (mod : ι → Prop) [DecidablePred mod]
    (leak dx dy : ι → ℝ) (c ε δ : ℝ),
    0 ≤ ε → 0 ≤ δ →
    (∀ t ∈ s, ¬ mod t → leak t = 0 ∧ dx t = 0 ∧ dy t = 0) →
    (∀ t ∈ s, mod t → |leak t| ≤ ε) →
    (∀ t ∈ s, mod t → |dx t - c * dy t| ≤ δ) →
    |∑ t ∈ s, leak t| ≤ (s.filter mod).card * ε ∧
    |(∑ t ∈ s, dx t) - c * (∑ t ∈ s, dy t)| ≤ (s.filter mod).card * δ

/-- Polarization click form (`Collision/AllPay`). -/
def click {α : Type*} (sq : α → α → ℝ) (x y z : α) : ℝ :=
  (sq x y + sq x z - sq y z) / 2

/-- Public task 9 (`Collision/Venue` + `Collision/AllPay`):
unit-scale `Room` normalization, `unit_leak` division bound,
`click` polarization symmetry/linearity, and weighted averaging fold (`folded`). -/
def CollVenueClick : Prop :=
  (∀ (dmin dim L ε : ℝ),
    0 < dmin → dmin ≤ dim → 0 ≤ L → L ≤ ε → L / dim ≤ ε / dmin) ∧
  (∀ {α : Type*} (sq : α → α → ℝ) (x y z : α),
    sq y z = sq z y → click sq x y z = click sq x z y) ∧
  (∀ {α : Type*} (sq : α → α → ℝ) (x y : α),
    sq x x = 0 → sq y y = 0 → sq x y = sq y x → click sq x x y = 0 ∧ click sq x y y = sq x y) ∧
  (∀ {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (x y z : E),
    click (fun u v => ‖u - v‖ ^ 2) x y z = inner ℝ (x - y) (x - z)) ∧
  (∀ {ι α : Type*} (s : Finset ι) (w : ι → ℝ) (sq : α → α → ℝ)
    (X Y Z : ι → α) (mXY mXZ mYZ δ : ℝ),
    (∀ i ∈ s, 0 ≤ w i) →
    |∑ i ∈ s, w i * sq (X i) (Y i) - mXY| ≤ δ →
    |∑ i ∈ s, w i * sq (X i) (Z i) - mXZ| ≤ δ →
    |∑ i ∈ s, w i * sq (Y i) (Z i) - mYZ| ≤ δ →
    |(∑ i ∈ s, w i * click sq (X i) (Y i) (Z i)) - (mXY + mXZ - mYZ) / 2| ≤ 3 * δ / 2)

end Conjectures.Bsd.UpperCollisionWave2V1.Venue
