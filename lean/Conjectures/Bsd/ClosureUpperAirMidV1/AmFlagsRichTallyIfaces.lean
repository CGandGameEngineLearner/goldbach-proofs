import Mathlib

/-!
Pure signature-only interfaces for `Flags/{MeanValue,Curvature}`,
`Rich/Minimax`, and `Tally/{Bounds,ValBounds}`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirMidV1.FlagsRichTally

/-- Quasibilinear CAT(0) lattice-metric arena modeled verbatim on
`OAI/NumberTheory/RankCircuits/Flags/Curvature.lean` (`Arena.Pt`).
Satisfied by `V = ℝ` with `smul t x = max t 0 * x`, `pair x y = x * y`,
`norm x = |x|`, and `d x y = |x - y|`. -/
structure QuasiArena (V : Type*) [AddCommMonoid V] [Lattice V] where
  smul : ℝ → V → V
  pair : V → V → ℝ
  norm : V → ℝ
  d : V → V → ℝ
  d_sq : ∀ X Y : V, d X Y ^ 2 = norm X ^ 2 + norm Y ^ 2 - 2 * pair X Y
  d_nonneg : ∀ X Y : V, 0 ≤ d X Y
  d_comm : ∀ X Y : V, d X Y = d Y X
  d_self : ∀ X : V, d X X = 0
  d_eq_zero : ∀ X Y : V, d X Y = 0 → X = Y
  pair_comm : ∀ X Y : V, pair X Y = pair Y X
  pair_superadd : ∀ X Y Z : V, pair X Z + pair Y Z ≤ pair (X + Y) Z
  pair_smul : ∀ (t : ℝ) (X Y : V), pair (smul t X) Y = max t 0 * pair X Y
  norm_smul : ∀ (t : ℝ) (X : V), norm (smul t X) = max t 0 * norm X
  norm_add_sq : ∀ X Y : V, norm (X + Y) ^ 2 = norm X ^ 2 + norm Y ^ 2 + 2 * pair X Y
  norm_nonneg : ∀ X : V, 0 ≤ norm X
  norm_zero : norm 0 = 0
  pair_zero_left : ∀ X : V, pair 0 X = 0
  norm_seg_sq : ∀ (X Y : V) (t : ℝ), 0 ≤ t → t ≤ 1 →
    norm (smul (1 - t) X + smul t Y) ^ 2 =
      (1 - t) * norm X ^ 2 + t * norm Y ^ 2 - t * (1 - t) * d X Y ^ 2
  pair_sort : ∀ X Z Y W : V,
    pair X Z + pair Y W ≤ pair (X ⊓ Y) (Z ⊓ W) + pair (X ⊔ Y) (Z ⊔ W)
  norm_sort_sq : ∀ X Y : V,
    norm (X ⊓ Y) ^ 2 + norm (X ⊔ Y) ^ 2 = norm X ^ 2 + norm Y ^ 2

/-- Segment interpolation inside a `QuasiArena`. -/
def QuasiArena.seg {V : Type*} [AddCommMonoid V] [Lattice V]
    (A : QuasiArena V) (X Y : V) (t : ℝ) : V :=
  A.smul (1 - t) X + A.smul t Y

/-- Public task 1 (`Flags/{MeanValue,Curvature}.lean`): left-slope mean-value
principle and squared-increment variant on `[a, b]`, plus CAT(0) curvature,
quasibilinear difference Cauchy-Schwarz, quadrilateral inequality, segment
joint convexity with length defect, and lattice sorting contraction. -/
def AmFlagsMeanCurvature : Prop :=
  (∀ (a b : ℝ) (f : ℝ → ℝ), a ≤ b → ContinuousOn f (Set.Icc a b) →
    (∀ x, a < x → x ≤ b → ∀ δ : ℝ, 0 < δ →
      ∃ y, a ≤ y ∧ y < x ∧ f x ≤ f y + δ * (x - y)) →
    f b ≤ f a) ∧
  (∀ (a b c : ℝ) (f : ℝ → ℝ), a ≤ b → ContinuousOn f (Set.Icc a b) →
    (∀ x y, a ≤ x → x ≤ y → y ≤ b → f y ≤ f x + c * (y - x) ^ 2) →
    f b ≤ f a) ∧
  (∀ (V : Type*) [AddCommMonoid V] [Lattice V] (A : QuasiArena V) (X Y Z W : V),
    A.pair X Z + A.pair Y W - A.pair X W - A.pair Y Z ≤ A.d X Y * A.d Z W ∧
    A.d X W ^ 2 + A.d Y Z ^ 2 ≤ A.d X Z ^ 2 + A.d Y W ^ 2 + 2 * A.d X Y * A.d Z W ∧
    A.d X Z ≤ A.d X Y + A.d Y Z ∧
    A.d (X + Z) (Y + W) ≤ A.d X Y + A.d Z W ∧
    |A.pair X Z + A.pair Y W - A.pair X W - A.pair Y Z| ≤ A.d X Y * A.d Z W ∧
    |A.d X Z - A.d Y Z| ≤ A.d X Y ∧
    A.d (X ⊓ Y) (Z ⊓ W) ^ 2 + A.d (X ⊔ Y) (Z ⊔ W) ^ 2 ≤ A.d X Z ^ 2 + A.d Y W ^ 2 ∧
    A.d (X ⊔ Z) (Y ⊔ Z) ≤ A.d X Y ∧
    A.d (X ⊓ Z) (Y ⊓ Z) ≤ A.d X Y) ∧
  (∀ (V : Type*) [AddCommMonoid V] [Lattice V] (A : QuasiArena V) (X Y Z W : V)
    (t : ℝ), 0 ≤ t → t ≤ 1 →
    A.d (A.seg X Y t) Z ^ 2 ≤
      (1 - t) * A.d X Z ^ 2 + t * A.d Y Z ^ 2 - t * (1 - t) * A.d X Y ^ 2 ∧
    A.d (A.seg X Y t) (A.seg Z W t) ^ 2 ≤
      (1 - t) * A.d X Z ^ 2 + t * A.d Y W ^ 2 - t * (1 - t) * (A.d X Y - A.d Z W) ^ 2)

/-- Convexity relative to an abstract segment operation (`Rich/Minimax.lean`). -/
def JConv {α : Type*} (w : ℝ → α → α → α) (f : α → ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → ∀ x y : α, f (w t x y) ≤ (1 - t) * f x + t * f y

/-- Public task 2 (`Rich/Minimax.lean`): finite sign-crossing boundary lemma on
`Fin n`, convex combination zero ratio, two-point exact minimax interpolation,
and finite-mesh `2M / (n - 1)` minimax theorem for pairs of `JConv` costs. -/
def AmRichMinimaxSegment : Prop :=
  (∀ (n : ℕ) (p : Fin n → Prop), 0 < n →
    (∃ i, p i ∧ i.val = 0) ∨
    (∃ i, ¬ p i ∧ i.val + 1 = n) ∨
    (∃ i j, ¬ p i ∧ p j ∧ j.val = i.val + 1)) ∧
  (∀ x y : ℝ, 0 ≤ x → y ≤ 0 →
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * x + t * y = 0) ∧
  (∀ (α : Type*) (w : ℝ → α → α → α) (f g : α → ℝ) (t : ℝ) (x₁ x₂ : α),
    JConv w f → JConv w g → 0 ≤ t → t ≤ 1 →
    0 ≤ f x₁ - g x₁ → f x₂ - g x₂ ≤ 0 →
    (∀ z : α, t * f x₁ + (1 - t) * g x₁ ≤ t * f z + (1 - t) * g z) →
    (∀ z : α, t * f x₂ + (1 - t) * g x₂ ≤ t * f z + (1 - t) * g z) →
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      ∀ z : α, max (f (w s x₁ x₂)) (g (w s x₁ x₂)) ≤ max (f z) (g z)) ∧
  (∀ (α : Type*) (w : ℝ → α → α → α) (f g : α → ℝ) (n : ℕ) (M : ℝ) (x : Fin n → α),
    JConv w f → JConv w g → 2 ≤ n → 0 ≤ M →
    (∀ i : Fin n, f (x i) - g (x i) ≤ 2 * M) →
    (∀ (i : Fin n) (z : α),
      ((i.val : ℝ) / (n - 1 : ℝ)) * f (x i) + (1 - (i.val : ℝ) / (n - 1 : ℝ)) * g (x i) ≤
      ((i.val : ℝ) / (n - 1 : ℝ)) * f z + (1 - (i.val : ℝ) / (n - 1 : ℝ)) * g z) →
    ∃ (i j : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      ∀ z : α, max (f (w s (x i) (x j))) (g (w s (x i) (x j))) ≤
        max (f z) (g z) + 2 * M / (n - 1 : ℝ))

/-- Linear sum operator over an ordered field (`Tally/Bounds.lean`). -/
structure LinearSum (K : Type*) [Field K] [LinearOrder K] (ι : Type*) where
  S : (ι → K) → K
  Valid : (ι → K) → Prop
  mass : K
  valid_zero : Valid 0
  zero_eq : S 0 = 0
  valid_sub : ∀ {f g : ι → K}, Valid f → Valid g → Valid (f - g)
  sub_eq : ∀ {f g : ι → K}, Valid f → Valid g → S (f - g) = S f - S g

/-- Attainment / pigeonhole principle for a `LinearSum` (`Tally/Bounds.lean`). -/
structure AttainsLaw {K : Type*} [Field K] [LinearOrder K] {ι : Type*}
    (L : LinearSum K ι) (Q : (ι → Prop) → Prop) : Prop where
  sure : ∀ {p : ι → Prop}, (∀ i, p i) → Q p
  bound : ∀ {p : ι → Prop} {f : ι → K}, Q p → L.Valid f →
    (L.mass = 0 ∧ L.S f = 0) ∨
    (0 < L.mass ∧ ∃ i, p i ∧ L.S f ≤ L.mass * f i)

/-- Public task 3 (`Tally/{Bounds,ValBounds}.lean`): difference attainment,
monotonicity, equality, strict monotonicity under positive mass, and
scale-bounded approximate dominance (`≤ C * ε`) for `AttainsLaw`. -/
def AmTallyAttainsBounds : Prop :=
  ∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ι : Type*) (L : LinearSum K ι) (Q : (ι → Prop) → Prop)
    (_hA : AttainsLaw L Q) (p : ι → Prop) (f g : ι → K),
    Q p → L.Valid f → L.Valid g →
    ((L.mass = 0 ∧ L.S f - L.S g = 0) ∨
      (0 < L.mass ∧ ∃ i, p i ∧ L.S f - L.S g ≤ L.mass * (f i - g i))) ∧
    ((∀ i, p i → f i ≤ g i) → L.S f ≤ L.S g) ∧
    ((∀ i, p i → f i = g i) → L.S f = L.S g) ∧
    (0 < L.mass → (∀ i, p i → f i < g i) → L.S f < L.S g) ∧
    (∀ (C ε : K), 0 ≤ C → 0 ≤ ε → L.mass ≤ C →
      (∀ i, p i → f i ≤ g i + ε) → L.S f ≤ L.S g + C * ε)

end Conjectures.Bsd.UpperAirMidV1.FlagsRichTally
