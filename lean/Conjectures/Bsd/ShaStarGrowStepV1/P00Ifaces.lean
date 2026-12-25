import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure signature-only M20 reserve pack decomposing `L-bsd-sha-star-grow-step-v1`
(`Conjectures.Bsd.ShaStarEuclidGoalV1.StarGrowStepProp`) into 6 coarse real
on-spine pillars matching `OAI/NumberTheory/EllipticRank/Star/Growth/Step.lean`:
1. `Price.Geometry` (`RankCircuits/PriceGeometry/Assembly.lean`)
2. `Bose.width_formula` (`RankCircuits/Bose/Assembly.lean`)
3. `Star.Capacity.screen` (`EllipticRank/Star/Capacity/Dual.lean`)
4. `Star.Growth.rigid` (`EllipticRank/Star/Growth/Rigid.lean`)
5. `Star.Clone.Ready.clone` (`EllipticRank/Star/Clone/Compact.lean`)
6. `Star.Growth.Rich.step` stitch into `StarGrowStepProp` (`Growth/Step.lean`)

Reuses verbatim `ClosureShaAvInitialBaseV1` (`Price`, `MPrice`, `Layout`,
`WireLaws`, `Between`, `trivAV`, `Tripod`, `Hub`, `Ray`, `shared`) and
`ClosureShaStarEuclidGoalV1` (`StarDuo`, `StarRich`, `StarFlats`,
`StarGrowStepProp`).

Zero theorems, zero lemmas, zero global instances, zero proof bodies, zero
shadow definitions, and zero custom tactics are declared here.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaStarGrowV1

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaStarEuclidGoalV1
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.EllipticRank.Star
open scoped Classical

/-! ## Pure verbatim data definitions (zero proofs, zero instances) -/

/-- Rate price at trivial absolute value (`Star/Capacity/Spot.lean:20`). -/
abbrev SgRate {S : Type} (W : Finset S → ℝ) := Price W (trivAV ℚ)

/-- Binary payload index (`Star/Capacity/Sample.lean:25`). -/
abbrev SgBits (n : ℕ) := Fin n → Bool

/-- Whole rational number (`RankCircuits/Modular/Binary.lean:23`). -/
def SgWhole (x : ℚ) : Prop := ∃ z : ℤ, x = z

/-- Price extension along a site map (`RankCircuits/PriceGeometry/Basic.lean:81`). -/
def SgPriceExtends {S T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    {W : Finset S → ℝ} {W' : Finset T → ℝ}
    (q : Price W' v) (f : S → T) (p : Price W v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X) (t : X → K),
    q.val (L.map f) t = p.val L t

/-- Verbatim `Box ι = EuclideanSpace ℝ ι` (`Star/Screen/Tangent.lean:35`). -/
abbrev SgBox (ι : Type) := EuclideanSpace ℝ ι

/-- Verbatim `Loft ι = EuclideanSpace ℝ (Option ι)` (`Star/Screen/Tangent.lean:36`). -/
abbrev SgLoft (ι : Type) := SgBox (Option ι)

/-- Verbatim orthogonal pillar (`Star/Screen/Test.lean:25`). -/
def SgPillar {S E : Type} [NormedAddCommGroup E] (d : S → S → ℝ)
    (f : E → S) (w : S) (a : ℝ) : Prop :=
  ∃ g : E → ℝ → S, (∀ x, g x 0 = f x) ∧ g 0 1 = w ∧
    ∀ x t y u, d (g x t) (g y u) ^ 2 = dist x y ^ 2 + (t - u) ^ 2 * a ^ 2

/-- Controlled vector layout (`Star/CV.lean:17`). -/
abbrev SgCvLay {S I : Type} (f : I → S) (s : S) (A D : Type) :=
  (Layout.shared f A).prod (Layout.atom s D)

/-- Controlled vector tensor (`Star/CV.lean:21`). -/
def sgCv {A D : Type} (I : Type) [Nonempty I] (v : A → D → ℚ) (p : (I → A) × D) : ℚ :=
  shared I A ℚ p.1 * v (p.1 Classical.ofNonempty) p.2

/-- Capacity beyond the `D` line with payload at least `N` bits
(`Star/Capacity/Sample.lean:31`). -/
def SgHit {S I : Type} [Fintype I] [Nonempty I] {W : Finset S → ℝ}
    (p : SgRate W) (f : I → S) (t : S) (D : ℝ) (N : ℕ) : Prop :=
  ∃ (a b : ℕ), N ≤ b ∧ ∃ v : SgBits a → SgBits b → ℚ, (∀ i j, SgWhole (v i j)) ∧
    p.val (Layout.shared f (SgBits a)) (shared I _ _) + ↑(b * (D * Real.log 2)) <
    p.val (SgCvLay f t (SgBits a) (SgBits b)) (sgCv I v)

/-- Two-page cut (`Star/Twist/Cut.lean:17`). -/
structure SgCut (S : Type) where
  left : Set S
  right : Set S
  disjoint : Disjoint left right
  root : S
  left_out : root ∉ left
  right_out : root ∉ right

/-- Wall of a cut (`Star/Twist/Cut.lean:26`). -/
def SgCut.wall {S : Type} (C : SgCut S) : Set S := (C.left ∪ C.right)ᶜ

/-- Together relation on a cut (`Star/Twist/Wire.lean`). -/
def SgTogether {S : Type} (C : SgCut S) (x y : S) : Prop :=
  (x ∉ C.right ∧ y ∉ C.right) ∨ (x ∉ C.left ∧ y ∉ C.left)

/-- Cloning setup on two pages (`Star/Clone/Compact.lean:20`). -/
structure SgReady {S : Type} (C : SgCut S) (d : S → S → ℝ) (a b v : S) : Prop where
  left : a ∉ C.right
  right : b ∉ C.left
  wall : v ∈ C.wall
  collapse : d a b = 0
  unit : d v C.root = 1
  one : d a C.root = 1
  two : d b C.root = 1
  supply {I : Type} [Fintype I] [Nonempty I] (f : I → S) (hf : ∀ i, f i ∈ C.wall)
      {D : ℝ} (hD : D < 1) :
    ∃ p : MPrice S, (∀ x y, p.d x y = d x y) ∧ ∀ N, SgHit p.price f a D N

/-- Standard `Price.Geometry` payload (`RankCircuits/PriceGeometry/Interface.lean:20`). -/
structure SgPriceGeometry : Prop where
  laws {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) : WireLaws p.d
  cat {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b m : S}
    (h : Between p.d a b m t) (z : S) :
    p.d m z ^ 2 ≤ (1 - t) * p.d a z ^ 2 + t * p.d b z ^ 2 - t * (1 - t) * p.d a b ^ 2
  insert_many {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) {I : Type}
    (a b : I → S) (t : I → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ W' : Finset (S ⊕ I) → ℝ, ∃ q : Price W' v, SgPriceExtends q Sum.inl p ∧
      ∀ i, Between q.d (.inl (a i)) (.inl (b i)) (.inr i) (t i)

/-! ## 6 coarse M20 on-spine pillar Props (`1 <= pb <= 24`, `depends_on: []`) -/

/-- Pillar 1 (`RankCircuits/PriceGeometry/Assembly.lean`): full `Price.Geometry`
(`laws`, `cat`, `insert_many`) over `ClosureShaAvInitialBaseV1.OAI...ERH.Price`. -/
def SgPriceGeometryProp : Prop := SgPriceGeometry

/-- Pillar 2 (`RankCircuits/Bose/Assembly.lean`): `Bose.width_formula` —
width on any Euclidean slice of an `ERH.Price` equals the slice Gaussian width
function (`width_formula` + `Doubling`). -/
def SgBoseWidthProp : Prop :=
  ∀ {S K E : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Price W v) (σ : E → S),
    (∀ x y, P.d (σ x) (σ y) = dist x y) →
    ∀ {s : Finset E}, s.Nonempty →
      0 ≤ W (s.image σ) ∧
      (∀ t : Finset E, t.Nonempty → s ⊆ t → W (s.image σ) ≤ W (t.image σ)) ∧
      (∀ (ι : Type) [Fintype ι] (f : SgBox ι → S) (w : S) (a : ℝ),
        0 < a → SgPillar P.d f w a →
        ∀ (u : Finset (SgBox ι)), u.Nonempty →
          W (insert w (u.image f)) - W (u.image f) ≥ 0)

/-- Pillar 3 (`Star/Capacity/Dual.lean` — `Capacity.screen`):
orthogonal Euclidean dimensions turn width control into `SgHit` capacity. -/
def SgCapacityScreenProp : Prop :=
  SgPriceGeometry →
  ∀ {S I ι : Type} [Fintype I] [Nonempty I] [Fintype ι]
    {W : Finset S → ℝ} (p : SgRate W) {f : I → S} {t : S} {D ρ A : ℝ},
    1 < ρ →
    (Fintype.card I : ℝ) ≤ ρ ^ (Fintype.card ι + 1) →
    ∀ (g : SgLoft ι → S), (∀ x y, p.d (g x) (g y) = dist x y) →
    0 ≤ A →
    (∀ i, ∃ a ∈ Set.Ioc (0 : ℝ) A, SgPillar p.d g (f i) a) →
    D + ρ * A < p.d t (g 0) →
    ∀ N : ℕ, SgHit p f t D N

/-- Pillar 4 (`Star/Growth/Rigid.lean` — `Growth.rigid`):
half-space isometry gluing for `MPrice` under `SgPriceGeometry`. -/
def SgGrowthRigidProp : Prop :=
  SgPriceGeometry →
  ∀ {S E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : MPrice S} {f : E → S} {k : E → ℝ},
    Continuous k →
    (∀ x y : E, 0 ≤ k x → 0 ≤ k y → p.d (f x) (f y) = dist x y) →
    (∀ x y : E, k x ≤ 0 → k y ≤ 0 → p.d (f x) (f y) = dist x y) →
    ∀ {a b : E}, 0 < k a → k b < 0 →
    p.d (f a) (f b) = dist a b →
    ∀ x y : E, 0 ≤ k x → k y ≤ 0 →
    p.d (f x) (f y) = dist x y

/-- Pillar 5 (`Star/Clone/Compact.lean` — `Clone.Ready.clone`):
two-page ultraproduct cloning for `MPrice`. -/
def SgCloneCompactProp : Prop :=
  ∀ {S : Type} {C : SgCut S} {d : S → S → ℝ} {a b v : S},
    SgReady C d a b v →
    ∃ p : MPrice S,
      (∀ x y, SgTogether C x y → p.d x y = d x y) ∧
      p.d a b = 2

/-- Pillar 6 (`Star/Growth/Step.lean` — `Growth.Rich.step` stitch):
combines Pillars 1, 3, 4, 5 to close `Conjectures.Bsd.ShaStarEuclidGoalV1.StarGrowStepProp`. -/
def SgGrowStepStitchProp : Prop :=
  SgPriceGeometryProp →
  SgCapacityScreenProp →
  SgGrowthRigidProp →
  SgCloneCompactProp →
    StarGrowStepProp

end Conjectures.Bsd.ShaStarGrowV1
