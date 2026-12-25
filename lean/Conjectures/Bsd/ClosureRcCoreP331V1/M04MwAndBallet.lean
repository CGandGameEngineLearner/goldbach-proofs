import Mathlib

/-!
Pure signature-only analytic and geometric cores for
OAI.NumberTheory.RankCircuits.MW.Tango (Market, Epigraph, Live, Doublet, Supports)
and the non-overlapping OAI.NumberTheory.RankCircuits.Torque.Ballet delta
(Funds, discrete moment and signal stability bounds).

Zero overlap with ClosureMwTangoBurst (Tango.Axis/Chip/locus/gram/force),
ClosurePatchUpperBalletAirV4, or p271 (SweetBalletRunV4 / SweetBalletPerfV4).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero axioms, zero placeholders, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.RcCoreP331V1.MwBallet

open MeasureTheory

/-- Euclidean squared mass of a finite real vector. -/
def mass {ι : Type*} [Fintype ι] (z : ι → ℝ) : ℝ :=
  ∑ i : ι, (z i) ^ 2

/-- Rooted metric bracket (dist y x ^ 2 + dist y z ^ 2 - dist x z ^ 2) / 2. -/
def br {X : Type*} [PseudoMetricSpace X] (y x z : X) : ℝ :=
  (dist y x ^ 2 + dist y z ^ 2 - dist x z ^ 2) / 2

/-- Spectral pole direction among single coordinates and pairs. -/
inductive Pole (ι : Type) where
  | single (i : ι)
  | plus (i j : ι) (h : i ≠ j)
  | minus (i j : ι) (h : i ≠ j)

/-- Integer direction vector of a pole. -/
def Pole.vec {ι : Type} [DecidableEq ι] : Pole ι → ι → ℤ
  | .single i => Pi.single i 1
  | .plus i j _ => Pi.single i 1 + Pi.single j 1
  | .minus i j _ => Pi.single i 1 - Pi.single j 1

/-- Mark matrix indexed by column and label coordinates. -/
abbrev Mark (ι : Type) := ι → ι → ℝ

/-- Shift mark matrix induced by pushing label z along pole L. -/
def push {ι : Type} [DecidableEq ι] (L : Pole ι) (z : ι → ℝ) : Mark ι :=
  fun i j => (L.vec i : ℝ) * z j

/-- Admissible label vector with 2 * z j in subring R. -/
def Admits {ι : Type} (R : Subring ℝ) (z : ι → ℝ) : Prop :=
  ∀ j : ι, 2 * z j ∈ R

/-- Admissible mark matrix: every row is admissible. -/
def Valid {ι : Type} (R : Subring ℝ) (W : Mark ι) : Prop :=
  ∀ i : ι, Admits R (W i)

/-- Lower semicontinuous epigraph bound (matching MW.Tango.NearLower). -/
def NearLower {X : Type*} [PseudoMetricSpace X]
    (P : X → ℝ → Prop) (y : X) (p : ℝ) : Prop :=
  ∀ q : ℝ, q < p → ∃ δ : ℝ, 0 < δ ∧ ∀ x h, P x h → dist y x < δ → q ≤ h

/-- Closed convex epigraph under a blending segment map seg. -/
structure Epigraph {X : Type*} [PseudoMetricSpace X]
    (seg : X → X → ℝ → X) (P : X → ℝ → Prop) : Prop where
  nn : ∀ ⦃x h⦄, P x h → 0 ≤ h
  closed : ∀ x h, (∀ ε : ℝ, 0 < ε →
    ∃ y k, P y k ∧ dist x y < ε ∧ k < h + ε) → P x h
  convex : ∀ ⦃t x y h k⦄, 0 ≤ t → t ≤ 1 → P x h → P y k →
    P (seg x y t) ((1 - t) * h + t * k)

/-- Test shift price at a regular point (matching MW.Tango.Bid). -/
def Bid {ι : Type} [DecidableEq ι] {X : Type*}
    (R : Subring ℝ) (Reg : X → Prop) (Price : Mark ι → X → ℝ → Prop)
    (W : Mark ι) (L : Pole ι) (z : ι → ℝ) (x : X) (h : ℝ) : Prop :=
  Admits R z ∧ Reg x ∧ Price (W + push L z) x h

/-- Pair interaction sum in the doublet inequality. -/
def Qpair {ι : Type} [Fintype ι] {X : Type*} [PseudoMetricSpace X]
    (y : X) {I : Type} [Fintype I] (w : I → ℝ)
    (z : I → ι → ℝ) (F : I → X) : ℝ :=
  (∑ i : I, ∑ j : I, w i * w j * mass (z i - z j) * br y (F i) (F j)) / 2

/-- Mixed linear term in the doublet inequality. -/
def Lmix {ι : Type} [Fintype ι] {X : Type*} [PseudoMetricSpace X]
    (y x : X) (A B : ℝ) {I : Type} [Fintype I] (w : I → ℝ)
    (z : I → ι → ℝ) (F : I → X) : ℝ :=
  ∑ i : I, w i * (A * mass (z i) + B) * br y (F i) x

/-- Moreau-envelope lower support inequality (matching MW.Tango.Supports). -/
def Supports {X : Type*} [PseudoMetricSpace X]
    (τ k : ℝ) (y step : X) (Price : X → ℝ → Prop) : Prop :=
  ∀ x h, Price x h → br y step x - dist y x ^ 2 / 2 ≤ τ * (h - k)

/-- Charge doublet inequality in epigraph form (matching MW.Tango.Doublet). -/
def Doublet {ι : Type} [Fintype ι] {X : Type*} [PseudoMetricSpace X]
    (y : X) (Ready : (ι → ℝ) → X → ℝ → Prop)
    (Price Energy : X → ℝ → Prop) : Prop :=
  ∀ {I : Type} [Fintype I] (w : I → ℝ) (z : I → ι → ℝ)
    (F : I → X) (h p : I → ℝ) (m A B : ℝ),
    (∀ i, Ready (z i) (F i) (h i)) → (∀ i, Ready (-z i) y (p i)) →
    (∀ i, 0 ≤ w i) → 0 < m →
    A = 2 * ∑ i, w i → B = 2 * ∑ i, w i * mass (z i) → 0 < A → 0 < B →
    ∃ x H J, Price x H ∧ Energy x J ∧
      m * (A * H + B * J) + A * B * dist y x ^ 2 - Lmix y x A B w z F +
        Qpair y w z F ≤ m * ∑ i, w i * (h i + p i)

/-- Market axioms for mixed tango support (matching MW.Tango.Market). -/
structure Market (ι : Type) [Fintype ι] [DecidableEq ι]
    (X : Type*) [PseudoMetricSpace X] where
  R : Subring ℝ
  fine : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < (n : ℝ) ∧ (n : ℝ)⁻¹ ∈ R ∧ (n : ℝ)⁻¹ < ε
  seg : X → X → ℝ → X
  cat : ∀ x y z t, 0 ≤ t → t ≤ 1 → dist z (seg x y t) ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2
  joint : ∀ x y z u t, 0 ≤ t → t ≤ 1 →
    dist (seg x y t) (seg z u t) ^ 2 ≤ (1 - t) * dist x z ^ 2 + t * dist y u ^ 2
  Reg : X → Prop
  Price : Mark ι → X → ℝ → Prop
  Energy : Pole ι → X → ℝ → Prop
  epi : ∀ ⦃W⦄, Valid R W → Epigraph seg (Price W)
  restore : ∀ ⦃W⦄, Valid R W → ∀ y, Reg y → ∀ t, 0 < t → ∀ x h, Price W x h →
    ∃ x' h', Reg x' ∧ Price W x' h' ∧
      t * h' + dist y x' ^ 2 / 2 ≤ t * h + dist y x ^ 2 / 2
  energy_nn : ∀ ⦃L x e⦄, Energy L x e → 0 ≤ e
  bg : ∀ ⦃W⦄, Valid R W → ∀ L y,
    Doublet y (Bid R Reg Price W L) (Price W) (Energy L)

/-- Spot-finiteness ticket (matching MW.Tango.Market.Live). -/
structure Live {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Type*} [PseudoMetricSpace X]
    (M : Market ι X) (W : Mark ι) (x : X) : Prop where
  val : Valid M.R W
  finite : ∃ h, M.Price W x h

/-- Infimum spot price at x for mark W. -/
def Market.spot {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Type*} [PseudoMetricSpace X]
    (M : Market ι X) (W : Mark ι) (x : X) : ℝ :=
  sInf {h | M.Price W x h}

/-- Integrable nonnegative/bounded function with integral budget a
(matching Torque.Ballet.Funds, outside p271 Run/Perf scope). -/
structure Funds {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (a : ℝ) : Prop where
  integrable : Integrable f μ
  bound : (∫ x, f x ∂μ) ≤ a

/-- Discrete variance of a finite real signal under nonnegative weights. -/
def weightedMean {I : Type*} [Fintype I] (w f : I → ℝ) : ℝ :=
  ∑ i : I, w i * f i

/-- Weighted centered second moment. -/
def weightedVar {I : Type*} [Fintype I] (w f : I → ℝ) : ℝ :=
  ∑ i : I, w i * (f i - weightedMean w f) ^ 2

/-- Sweet-spot target 7 (MW.Tango Market/Epigraph/Live/Doublet core,
strictly disjoint from ClosureMwTangoBurst). -/
def MwTangoMarketEpigraphProp : Prop :=
  (∀ (X : Type) [PseudoMetricSpace X] (y x z : X),
    br y x z = br y z x ∧ |br y x z| ≤ dist y x * dist y z) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Type) [PseudoMetricSpace X]
      (M : Market ι X) (W : Mark ι) (x : X),
    Live M W x →
    M.Price W x (M.spot W x) ∧ 0 ≤ M.spot W x ∧ NearLower (M.Price W) x (M.spot W x)) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Type) [PseudoMetricSpace X]
      (M : Market ι X) (W : Mark ι) (x : X) (h h' : ℝ),
    Valid M.R W → M.Price W x h → h ≤ h' → M.Price W x h') ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : Subring ℝ) (L : Pole ι) (z : ι → ℝ),
    Admits R z → Valid R (push L z) ∧ Valid R (-push L z))

/-- Sweet-spot target 8 (Ballet delta: Funds closure laws, series budget,
and weighted moment shift stability — zero overlap with p271). -/
def BalletMomentSignalsProp : Prop :=
  (∀ (X : Type) [MeasurableSpace X] (μ : Measure X)
      (f g : X → ℝ) (a b : ℝ),
    Funds μ f a → Funds μ g b →
    Funds μ (fun x => f x + g x) (a + b) ∧
    (0 ≤ b → Funds μ (fun x => b * f x) (b * a))) ∧
  (∀ (X : Type) [MeasurableSpace X] (μ : Measure X)
      (f : ℕ → X → ℝ) (c : ℕ → ℝ),
    (∀ i, Measurable (f i)) →
    (∀ i x, 0 ≤ f i x) →
    (∀ i, Funds μ (f i) (c i)) →
    (∀ x, Summable (fun i => f i x)) →
    Summable c →
    Funds μ (fun x => ∑' i, f i x) (∑' i, c i)) ∧
  (∀ (I : Type) [Fintype I] (w f : I → ℝ) (s : ℝ),
    (∀ i, 0 ≤ w i) → (∑ i : I, w i = 1) →
    weightedVar w (fun i => f i + s) = weightedVar w f ∧
    weightedVar w (fun i => s * f i) = s ^ 2 * weightedVar w f ∧
    0 ≤ weightedVar w f)

end Conjectures.Bsd.RcCoreP331V1.MwBallet
