import Mathlib

/-!
Pure signature-only core for the nonarchimedean crystal radius and series layers
(OAI.NumberTheory.RankCircuits.Crystal.Radius, .Series, .Algebra), which feed
the Pas.Long port-end budget.

Covers: fogs (nonarchimedean absolute values on the complex field with a scale),
radii, balls, closeness, tightness, abstract crystal series, soft membership,
fractions and packs for arbitrary membership predicates, and the sweet-spot
proposition CrystalSeriesHardenProp.

The soft series, fractions and packs of the upstream file are stated through
their membership predicates (softAt, FrAt, PackAt), which unfold to exactly the
upstream membership fields.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero placeholders, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirSubsV1.Crystal

/-- A fog: a nonarchimedean absolute value on the complex field with a scale s of
size strictly between zero and one. -/
structure Fog where
  v : AbsoluteValue ℂ ℝ
  nonarch : IsNonarchimedean v
  s : ℂ
  pos : 0 < v s
  lt : v s < 1

namespace Fog

variable (p : Fog)

/-- Radius at level i. -/
def r (i : ℤ) : ℝ := p.v p.s ^ i

/-- Membership in the closed ball of level i. -/
def B (i : ℤ) (a : ℂ) : Prop := p.v a ≤ p.r i

/-- Closeness at level i. -/
def Same (i : ℤ) (a b : ℂ) : Prop := p.B i (a - b)

/-- Exact size at level i. -/
def Tight (i : ℤ) (a : ℂ) : Prop := p.v a = p.r i

end Fog

/-- An abstract crystal series: graded membership of bounded functions, closed
under inflation, sums, graded products, and bounded constants. -/
structure Series (p : Fog) (X D : Type*) [AddCommMonoid D] [Preorder D]
    [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D] where
  At : D → (X → ℂ) → Prop
  valid : ∀ {d f}, At d f → ∀ x, p.B 0 (f x)
  inflate : ∀ {d e f}, At d f → d ≤ e → At e f
  addAt : ∀ {d f g}, At d f → At d g → At d (f + g)
  mulAt : ∀ {d e f g}, At d f → At e g → At (d + e) (f * g)
  constAt : ∀ {a}, p.B 0 a → At 0 (fun _ => a)

variable {p : Fog} {X : Type*} {D : Type*} [AddCommMonoid D] [Preorder D]
  [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]

/-- Soft membership at closeness level n (the membership of the soft series). -/
def Series.softAt (S : Series p X D) (n : ℕ) (d : D) (f : X → ℂ) : Prop :=
  ∃ g, S.At d g ∧ ∀ x, p.Same (n : ℤ) (f x) (g x)

/-- Fraction membership with respect to a membership predicate. -/
def FrAt (p : Fog) (At : D → (X → ℂ) → Prop) (d : D) (f : X → ℂ) : Prop :=
  ∃ b, (∀ x, p.Tight 0 (b x)) ∧ At d b ∧ At d (b * f)

/-- A pack: a common tight denominator b with b and b times f members. -/
def PackAt (p : Fog) (At : D → (X → ℂ) → Prop) (d : D) (b f : X → ℂ) : Prop :=
  (∀ x, p.Tight 0 (b x)) ∧ At d b ∧ At d (b * f)

/-- Sweet-spot target (Crystal Radius plus Series plus Algebra, about 450 to 800
lines): the strict ultrametric sum rule; fractions are closed under inversion of
units and under division; soft fractions harden to exact numerator and
denominator pairs; soft fractions carry a common column pack for all powers up to
a bound; and soft inversion and inversion near one cost the stated grades. -/
def CrystalSeriesHardenProp : Prop :=
  (∀ (p : Fog) (i j : ℤ) (a b : ℂ), p.Tight i a → p.B j b → i < j → p.Tight i (a + b)) ∧
  (∀ (p : Fog) (X D : Type) [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D]
      [IsOrderedAddMonoid D] (S : Series p X D) (d e : D) (f g : X → ℂ),
    (FrAt p S.At d f → (∀ x, p.Tight 0 (f x)) → FrAt p S.At d f⁻¹) ∧
    (FrAt p S.At d f → FrAt p S.At e g → (∀ x, p.Tight 0 (g x)) →
      FrAt p S.At (d + e) (fun x => f x / g x)) ∧
    (∀ n : ℕ, 0 < n → FrAt p (S.softAt n) d f →
      ∃ a b : X → ℂ, S.At d a ∧ S.At d b ∧ (∀ x, p.Tight 0 (b x)) ∧
        ∀ x, p.Same (n : ℤ) ((b * f) x) (a x)) ∧
    (∀ n L : ℕ, FrAt p (S.softAt n) d f → FrAt p (S.softAt 1) e f →
      ∃ b : X → ℂ, ∀ i ≤ L, PackAt p (S.softAt n) (L • e + n • (d + e)) b (f ^ i)) ∧
    (∀ n : ℕ, S.softAt n d f → (∀ x, p.Tight 0 (f x)) → S.softAt 1 e f⁻¹ →
      S.softAt n (n • (d + e)) f⁻¹) ∧
    (∀ n : ℕ, S.softAt n d g → (∀ x, p.Same 1 (g x) 1) → S.softAt n (n • d) g⁻¹))

end Conjectures.Bsd.UpperAirSubsV1.Crystal
