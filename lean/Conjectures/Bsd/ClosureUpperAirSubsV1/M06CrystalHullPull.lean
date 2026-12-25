import Conjectures.Bsd.ClosureUpperAirSubsV1.M05CrystalSeries

/-!
Pure signature-only core for the crystal hull, pull, and descent layers
(OAI.NumberTheory.RankCircuits.Crystal.Hull, .Pull, .Descent), which feed the
Pas.Long port-end budget.

Covers: bounded linear hulls, approximate hulls, pulls between series, tensor and
adjoined memberships, and the sweet-spot proposition CrystalHullPullDescentProp.

As in the series file, the tensor series, adjoined series, and pulls are stated
through their membership predicates (tensorAt, adjoinAt, PullAt), which unfold to
exactly the upstream membership fields.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero placeholders, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirSubsV1.Crystal

/-- The bounded linear hull of a family of functions. -/
inductive Hull (p : Fog) {X : Type*} (M : (X → ℂ) → Prop) : (X → ℂ) → Prop
  | zero : Hull p M 0
  | basic {f : X → ℂ} (hf : M f) : Hull p M f
  | add {f g : X → ℂ} (hf : Hull p M f) (hg : Hull p M g) : Hull p M (f + g)
  | smul {f : X → ℂ} {a : ℂ} (hf : Hull p M f) (ha : p.B 0 a) : Hull p M (a • f)

/-- Approximate hull membership at level i. -/
def Through (p : Fog) {X : Type*} (i : ℤ) (M : (X → ℂ) → Prop) (f : X → ℂ) : Prop :=
  ∃ g, Hull p M g ∧ ∀ x, p.Same i (f x) (g x)

variable {p : Fog} {X Y : Type*} {D E : Type*}
  [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
  [AddCommMonoid E] [Preorder E] [CanonicallyOrderedAdd E] [IsOrderedAddMonoid E]

/-- A pull along k: one tight denominator packs every pulled-back member. -/
def PullAt (p : Fog) (SAt : D → (X → ℂ) → Prop) (d : D) (k : Y → X)
    (TAt : E → (Y → ℂ) → Prop) (e : E) : Prop :=
  ∃ b, ∀ f, SAt d f → PackAt p TAt e b (f ∘ k)

/-- Membership of the tensor series: the hull of products of members. -/
def tensorAt (S : Series p X D) (T : Series p Y E) (d : D × E) : (X × Y → ℂ) → Prop :=
  Hull p (fun u => ∃ f g, S.At d.1 f ∧ T.At d.2 g ∧ u = fun t => f t.1 * g t.2)

/-- Membership of the series with u adjoined: the hull of members times powers of u. -/
def adjoinAt (S : Series p X D) (u : X → ℂ) (d : D) : (X → ℂ) → Prop :=
  Hull p (fun g => ∃ f, ∃ i : ℕ, S.At d f ∧ g = f * u ^ i)

/-- Sweet-spot target (Crystal Hull plus Pull plus Descent on top of the series
layer, about 700 to 1,200 lines): hull decoding into a finite spanning family;
tensor membership from rows and columns; pulls combine into tensor pulls; pulls
survive adjoining a small element; and bounded linear forms over a subfield with a
separated residue family descend to subfield points keeping all bounds and all
tight values. -/
def CrystalHullPullDescentProp : Prop :=
  (∀ (p : Fog) (X Y : Type) [Fintype Y] (M : (X → ℂ) → Prop) (k : Y → X → ℂ)
      (f : X → ℂ), Hull p M f →
      (∀ a, M a → ∃ c : Y → ℂ, (∀ y, p.B 0 (c y)) ∧ a = ∑ y, c y • k y) →
      ∃ c : Y → ℂ, (∀ y, p.B 0 (c y)) ∧ f = ∑ y, c y • k y) ∧
  (∀ (p : Fog) (X Y D E : Type)
      [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
      [AddCommMonoid E] [Preorder E] [CanonicallyOrderedAdd E] [IsOrderedAddMonoid E]
      [Finite X] [Finite Y] (S : Series p X D) (T : Series p Y E) (d : D) (e : E)
      (m : X × Y → ℂ),
      (∀ (f : X → ℂ) (a : ℂ), S.At d f → (∀ x, p.B 0 (a * f x)) → S.At d (a • f)) →
      (∀ x, T.At e (fun y => m (x, y))) →
      (∀ y, S.At d (fun x => m (x, y))) →
      tensorAt S T (d, e) m) ∧
  (∀ (p : Fog) (X Y Z D E F : Type)
      [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
      [AddCommMonoid E] [Preorder E] [CanonicallyOrderedAdd E] [IsOrderedAddMonoid E]
      [AddCommMonoid F] [Preorder F] [CanonicallyOrderedAdd F] [IsOrderedAddMonoid F]
      (S : Series p X D) (T : Series p Y E) (U : Series p Z F) (d : D) (e : E)
      (x : Z → X) (y : Z → Y) (i j : F),
      PullAt p S.At d x U.At i → PullAt p T.At e y U.At j →
      PullAt p (tensorAt S T) (d, e) (fun t => (x t, y t)) U.At (i + j)) ∧
  (∀ (p : Fog) (X Y D E : Type)
      [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
      [AddCommMonoid E] [Preorder E] [CanonicallyOrderedAdd E] [IsOrderedAddMonoid E]
      (S : Series p X D) (T : Series p Y E) (d : D) (e e' : E) (k : Y → X) (n : ℕ)
      (u : X → ℂ),
      PullAt p S.At d k (T.softAt n) e → (∀ x, p.B 1 (u x)) →
      FrAt p (T.softAt n) e' (u ∘ k) →
      PullAt p (adjoinAt S u) d k (T.softAt n) (e + n • e')) ∧
  (∀ (p : Fog) (J R I : Type) [Fintype J] [Fintype R] (K : Subfield ℂ),
      Fintype.card J < Fintype.card R →
      ∀ (s : R → ℂ), (∀ t, p.B 0 (s t)) → (∀ t, s t ∈ K) →
      (∀ t t', t ≠ t' → p.Tight 0 (s t - s t')) →
      ∀ (S : Finset I) (A : J → I → ℂ), (∀ j i, A j i ∈ K) →
      ∀ (x : I → ℂ), (∀ j, p.B 0 (∑ i ∈ S, A j i * x i)) →
      ∃ y : I → ℂ, (∀ i, y i ∈ K) ∧
        (∀ j, p.B 0 (∑ i ∈ S, A j i * y i)) ∧
        (∀ j, p.Tight 0 (∑ i ∈ S, A j i * x i) → p.Tight 0 (∑ i ∈ S, A j i * y i)))

end Conjectures.Bsd.UpperAirSubsV1.Crystal
