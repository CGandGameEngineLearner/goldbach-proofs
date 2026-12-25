import Mathlib

/-!
Pure signature-only analytic and geometric core for
OAI.NumberTheory.RankCircuits.Aero (63/63 modules shared by Sha, Upper, Lower).

Models layouts, scored devices, column-bounded linear kernels, contextual
pricing Market, Asset quotient Floor, constant-speed Car/Train/Track legs,
and Window/Lane/Truck transport laws in pure Mathlib without any hidden
constants or sealed implementations.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero axioms, zero placeholders, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.RcCoreP331V1.Aero

/-- Abstract finite-scale site layout with width and locality morphisms. -/
structure Layout (S X : Type) where
  width : S → ℝ
  width_nonneg : ∀ s : S, 0 ≤ width s
  weight : X → ℝ
  weight_nonneg : ∀ x : X, 0 ≤ weight x

/-- Locality-preserving equivalence between two layouts. -/
def Layout.Local {S X Y : Type} (L : Layout S X) (M : Layout S Y) (e : X ≃ Y) : Prop :=
  (∀ s : S, L.width s = M.width s) ∧ (∀ x : X, L.weight x = M.weight (e x))

/-- Product layout over X x Y. -/
def Layout.prod {S X Y : Type} (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  width := fun s => L.width s + M.width s
  width_nonneg := fun s => add_nonneg (L.width_nonneg s) (M.width_nonneg s)
  weight := fun p => L.weight p.1 * M.weight p.2
  weight_nonneg := fun p => mul_nonneg (L.weight_nonneg p.1) (M.weight_nonneg p.2)

/-- Uniform column bound for a kernel matrix under an absolute value. -/
def ColumnBound {K X Y : Type} [Field K] [Fintype Y]
    (v : AbsoluteValue K ℝ) (na : Bool) (C : ℝ) (G : X × Y → K) : Prop :=
  ∀ x : X,
    if na then ∀ y : Y, v (G (x, y)) ≤ C
    else (∑ y : Y, v (G (x, y))) ≤ C

/-- Purity predicate restricting a kernel to finite-rank local support. -/
def PureKernel {S X Y K : Type} [Field K]
    (L : Layout S X) (M : Layout S Y) (G : X × Y → K) : Prop :=
  ∀ x y, G (x, y) ≠ 0 → L.weight x ≤ 1 + M.weight y

/-- Scored device carrying a layout, score weights, and typed payload. -/
structure Device (S A : Type) where
  X : Type
  loc : Layout S X
  w : X → ℝ
  val : X → A

/-- Unscored base device wrapper matching Aero.baseDev. -/
def baseDev {S X A : Type} (L : Layout S X) (f : X → A) : Device S A where
  X := X
  loc := L
  w := fun _ => 0
  val := f

/-- Product of two devices over a pair of layouts. -/
def Device.prod {S A B : Type} (D : Device S A) (E : Device S B) : Device S (A × B) where
  X := D.X × E.X
  loc := D.loc.prod E.loc
  w := fun p => D.w p.1 + E.w p.2
  val := fun p => (D.val p.1, E.val p.2)

/-- Scalar score shift (bonus) on a device. -/
def Device.bonus {S A : Type} (D : Device S A) (c : ℝ) : Device S A where
  X := D.X
  loc := D.loc
  w := fun x => D.w x + c
  val := D.val

/-- Contextual linear reader turning an A-valued device into a K-valued device. -/
structure Reader (S K A : Type) [Field K] [AddCommMonoid A] [Module K A] where
  eval : A →ₗ[K] K

/-- Apply a reader to a device. -/
def read {S K A : Type} [Field K] [AddCommMonoid A] [Module K A]
    (R : Reader S K A) (D : Device S A) : Device S K where
  X := D.X
  loc := D.loc
  w := D.w
  val := fun x => R.eval (D.val x)

/-- Contextual pricing market over devices (matching Aero.Market). -/
structure Market (S K : Type) [Field K] where
  v : AbsoluteValue K ℝ
  na : Bool
  k : ℝ
  worth : Device S K → EReal
  bonus : ∀ (D : Device S K) (c : ℝ), worth (D.bonus c) = worth D + (c : EReal)
  iso : ∀ {D E : Device S K} (e : D.X ≃ E.X),
    D.loc.Local E.loc e →
    (∀ x : D.X, D.val x = E.val (e x)) →
    (∀ x : D.X, D.w x = E.w (e x)) →
    worth D = worth E
  kernel : ∀ {A X Y : Type} [AddCommMonoid A] [Module K A] [Fintype X] [Fintype Y]
    {L : Layout S X} {M : Layout S Y} {f : X → A} {g : Y → A}
    (G : X × Y → K),
    PureKernel L M G →
    ColumnBound v na 1 G →
    (∀ y : Y, g y = ∑ x : X, G (x, y) • f x) →
    (R : Reader S K A) →
    worth (read R (baseDev M g)) ≤ worth (read R (baseDev L f))

/-- Contextual asset floor quotient (matching Aero.Floor, without sealed venue). -/
structure Floor {S K : Type} [Field K] (P : Market S K) (A : Type)
    [AddCommMonoid A] [Module K A] where
  carrier : Type 1
  ord : PartialOrder carrier
  mint : Device S A → carrier
  run : Reader S K A → carrier → EReal
  onto : Function.Surjective mint
  formula : ∀ (R : Reader S K A) (D : Device S A),
    run R (mint D) = P.worth (read R D)
  le_iff : ∀ {x y : carrier}, ord.le x y ↔ ∀ R : Reader S K A, run R x ≤ run R y

/-- Scene of metric sites with step-length bound (abstracting Aero.Car). -/
structure Scene where
  Site : Type
  Step : Site → Site → ℝ → Prop
  step_refl : ∀ x : Site, Step x x 0
  step_mono : ∀ {x y : Site} {a b : ℝ}, Step x y a → a ≤ b → Step x y b

/-- Nominally constant-speed record leg (matching Aero.Car). -/
structure Car (S : Scene) where
  site : ℝ → S.Site
  rate : ℝ
  step : ∀ x y : ℝ, S.Step (site x) (site y) |rate * (x - y)|

/-- Transport lane pairing source and target index sets (matching Aero.Convoy). -/
structure Lane where
  src : Type
  dst : Type
  mid : Type
  leftMap : src → mid
  rightMap : dst → mid

/-- Convoy truck bundling left, right, and middle devices along a lane. -/
structure Truck (S : Type) (L : Lane) (A : Type) where
  leftDev : Device S A
  rightDev : Device S A
  midDev : Device S A
  cost : ℝ
  cost_nonneg : 0 ≤ cost

/-- Sweet-spot target 4 (Aero Market/Floor quotient existence & monotonicity). -/
def AeroMarketFloorProp : Prop :=
  (∀ (S K A : Type) [Field K] [AddCommMonoid A] [Module K A] (P : Market S K),
    Nonempty (Floor P A)) ∧
  (∀ (S K A : Type) [Field K] [AddCommMonoid A] [Module K A] (P : Market S K)
      (F : Floor P A) (D : Device S A) (c : ℝ) (R : Reader S K A),
    F.run R (F.mint (D.bonus c)) = F.run R (F.mint D) + (c : EReal)) ∧
  (∀ (S K A : Type) [Field K] [AddCommMonoid A] [Module K A] (P : Market S K)
      (F : Floor P A) (D E : Device S A) (e : D.X ≃ E.X),
    D.loc.Local E.loc e →
    (∀ x : D.X, D.val x = E.val (e x)) →
    (∀ x : D.X, D.w x = E.w (e x)) →
    F.ord.le (F.mint D) (F.mint E) ∧ F.ord.le (F.mint E) (F.mint D))

/-- Sweet-spot target 5 (Aero Car/Convoy speed composition and transport laws). -/
def AeroConvoyScriptProp : Prop :=
  (∀ (S : Scene) (c : Car S) (t₀ t₁ : ℝ),
    S.Step (c.site t₀) (c.site t₁) (|c.rate| * |t₁ - t₀|)) ∧
  (∀ (S : Scene) (c : Car S) (a b t : ℝ),
    0 ≤ t → t ≤ 1 →
    S.Step (c.site ((1 - t) * a + t * b)) (c.site a) (t * |c.rate * (b - a)|)) ∧
  (∀ (S : Type) (L : Lane) (A : Type) (T : Truck S L A) (c : ℝ),
    0 ≤ c →
    ∃ T' : Truck S L A, T'.cost = T.cost + c ∧ T'.leftDev = T.leftDev.bonus c) ∧
  (∀ (S : Type) (X Y Z : Type) (L : Layout S X) (M : Layout S Y) (N : Layout S Z)
      (e₁ : X ≃ Y) (e₂ : Y ≃ Z),
    L.Local M e₁ → M.Local N e₂ → L.Local N (e₁.trans e₂))

end Conjectures.Bsd.RcCoreP331V1.Aero
