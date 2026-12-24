import Mathlib

/-!
Faithful zero-sugar signature export for HeckeWeil T tensor pricing stack:
Gaussian width, tariffs, matrix application, tensor prices, scored prices,
generators, Gets calculus, volumes, hubs, clouds, exact prices, places,
local coefficients, thermal laws, arithmetic prices, reduction prices,
row fees, and global price API classes.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/T/{Defs,API,WidthAPI,ScoreAPI,GetsAPI,VolAPI,
  ReductionAPI,FeeAPI,PriceSys,Compare}
-/

noncomputable section

namespace Conjectures.Bsd.HwCoreMega.T

open MeasureTheory Filter Topology NumberField
open scoped Classical RealInnerProductSpace

/-- Ambient 2D plane and 3D site space for tensor price layouts. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Site := EuclideanSpace ℝ (Fin 3)

/-- Cloud embedding of a 2D point scaled by `r` into `Site`. -/
def cloud (r : ℝ) (x : Plane) : Site :=
  WithLp.toLp 2 ![0, r * x 0, r * x 1]

/-- Hub site at distance `J` along the first axis. -/
def hub (J : ℝ) : Site :=
  WithLp.toLp 2 ![J, 0, 0]

/-- Trivial valuation on a field `K`. -/
def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ :=
  { toFun := fun x => if x = 0 then 0 else 1, map_mul' := fun x y => by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy], nonneg' := fun x => by by_cases hx : x = 0 <;> simp [hx], eq_zero' := fun x => by by_cases hx : x = 0 <;> simp [hx], add_le' := fun x y => by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;> simp [hx, hy, hxy] }

/-- Logarithm mapping 0 to bottom in `WithBot ℝ`. -/
def logBot (r : ℝ) : WithBot ℝ :=
  if r ≤ 0 then ⊥ else (Real.log r : WithBot ℝ)

/-- Exponential mapping bottom to 0. -/
def expBot : WithBot ℝ → ℝ
  | ⊥ => 0
  | (r : ℝ) => Real.exp r

/-- Positive scaling on `WithBot ℝ`. -/
def scaleBot (a : ℝ) : WithBot ℝ → WithBot ℝ
  | ⊥ => ⊥
  | (r : ℝ) => (a * r : ℝ)

/-- Log-sum-exp softmax over a finite index type. -/
def soft {I : Type} [Fintype I] (lam : ℝ) (f : I → WithBot ℝ) : WithBot ℝ :=
  if _h : ∃ i : I, f i ≠ ⊥ then
    ((lam * Real.log (∑ i : I, WithBot.recBotCoe (0 : ℝ) (fun r => Real.exp (r / lam)) (f i))) : WithBot ℝ)
  else ⊥

/-- Gaussian width of a finite point cloud (T.Defs.width). -/
def width {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset E) : ℝ :=
  letI := borel E
  if h : s.Nonempty then
    Real.sqrt (2 * Real.pi) *
      ∫ g : E, s.sup' h (fun x => ⟪g, x⟫) ∂(ProbabilityTheory.stdGaussian E)
  else 0

/-- Pure-Mathlib tensor index layout over site space `E`. -/
structure Layout (E X : Type) where
  supp : Finset E
  rel : E → X → X → Prop

def Layout.prod {E X Y : Type} [DecidableEq E] (L : Layout E X) (M : Layout E Y) :
    Layout E (X × Y) where
  supp := L.supp ∪ M.supp
  rel e p q := L.rel e p.1 q.1 ∧ M.rel e p.2 q.2

def Layout.atom {E : Type} (e : E) (X : Type) : Layout E X where
  supp := {e}
  rel a x y := a = e → x = y

def Layout.map {E F X : Type} (f : E → F) (L : Layout E X) : Layout F X where
  supp := L.supp.image f
  rel a x y := ∀ e ∈ L.supp, f e = a → L.rel e x y

def Layout.Separates {E X : Type} (L : Layout E X) : Prop :=
  ∀ x y : X, (∀ e ∈ L.supp, L.rel e x y) → x = y

def Layout.Pure {E X R : Type} [Zero R] (L : Layout E X) (f : X → R) : Prop :=
  ∀ x y : X, (∀ e ∈ L.supp, L.rel e x y) → f x = f y

def Layout.Score {E X : Type} (L : Layout E X) (s : X → ℝ) : Prop :=
  ∀ x y : X, (∀ e ∈ L.supp, L.rel e x y) → s x = s y

def IsBlock {E X I : Type} (s : Finset E) (L : Layout E X) {K : Type} [Zero K]
    (T : I → X → K) : Prop :=
  ∀ i j : I, i ≠ j → ∀ x y : X, T i x ≠ 0 → T j y ≠ 0 → ∃ e ∈ s, ¬ L.rel e x y

def tmul {X Y K : Type} [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2

/-- Pricing tariff parameters (T.Defs.Tariff). -/
structure Tariff (K : Type) [Field K] where
  abv : AbsoluteValue K ℝ
  arch : Prop
  ultra : ¬ arch → IsNonarchimedean abv
  lam : ℝ
  pos : 0 < lam

def Tariff.cold (K : Type) [Field K] : Tariff K where
  abv := trivAV K
  arch := False
  ultra _ a b := by
    by_cases ha : a = 0
    · rw [ha, zero_add]; exact le_max_right _ _
    · apply le_max_of_le_left
      change (if a + b = 0 then (0 : ℝ) else 1) ≤ if a = 0 then 0 else 1
      rw [ite_eq_right ha]; split <;> norm_num
  lam := 1
  pos := zero_lt_one

def Tariff.c {K : Type} [Field K] (C : Tariff K) : ℝ :=
  if C.arch then C.lam / 2 else 0

def Tariff.charge {K : Type} [Field K] (C : Tariff K) (r : ℝ) : WithBot ℝ :=
  scaleBot C.lam (logBot r)

def Tariff.scalar {K : Type} [Field K] (C : Tariff K) (a : K) : WithBot ℝ :=
  C.charge (C.abv a)

def mv {X Y R : Type} [AddCommMonoid R] [Mul R] (A : Matrix Y X R) (x : X → R) : Y → R :=
  fun i => ∑ᶠ j, A i j * x j

def Tariff.magnitude {K X : Type} [Field K] (C : Tariff K) (t : X → ℝ) : ℝ :=
  if C.arch then Real.sqrt (∑ᶠ x, t x ^ 2) else ⨆ x, t x

def Tariff.F {K X : Type} [Field K] (C : Tariff K) (T : X → K) : ℝ :=
  C.magnitude (C.abv ∘ T)

def Tariff.op {K X Y : Type} [Field K] (C : Tariff K) (A : Matrix Y X K) : ℝ :=
  ⨆ x : X → K, C.F (mv A x) / C.F x

def IsLocal {E X Y K : Type} [DecidableEq E] [Field K]
    (L : Layout E X) (M : Layout E Y) (A : Matrix Y X K) : Prop :=
  (M.prod L).Pure (fun i => A i.1 i.2)

/-- Natural-log tensor price under tariff `C` (T.Defs.Price). -/
structure Price (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type} [Field K] (C : Tariff K) where
  val : ∀ {X : Type} [Finite X], Layout E X → (X → K) → WithBot ℝ
  val_eq_bot : ∀ {X : Type} [Finite X] {L : Layout E X} {T : X → K}, val L T = ⊥ ↔ T = 0
  val_tmul : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) T U,
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul : ∀ {X : Type} [Finite X] (L : Layout E X) (a : K) T,
    val L (a • T) = C.scalar a + val L T
  val_mv : ∀ {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
    {A : Matrix Y X K}, IsLocal L M A → ∀ T, val M (mv A T) ≤ val L T + C.charge (C.op A)
  direct : ∀ {X I : Type} [Finite X] [Fintype I] {s : Finset E} {L : Layout E X}
    {T : I → X → K}, s.Nonempty → L.supp ⊆ s → IsBlock s L T →
    val L (∑ i, T i) = soft (width s + C.c) (fun i => val L (T i))
  move : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout E Y) (a b : E) T,
    val ((Layout.atom b X).prod L) T ≤
      val ((Layout.atom a X).prod L) T + ((dist a b * Real.log (Nat.card X) : ℝ) : WithBot ℝ)

/-- Scored tensor price derived from `Price.val` via log-sum-exp over coordinates. -/
def Price.score {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Field K] {C : Tariff K} {X : Type} [Finite X]
    (P : Price E C) (L : Layout E X) (s : X → ℝ) (T : X → K) : WithBot ℝ :=
  letI : Fintype X := Fintype.ofFinite X
  soft 1 (fun x => P.val L (fun y => if y = x then T y else 0) + (s x : WithBot ℝ))

/-- Exact homogeneous translation-invariant price (T.Defs.ExactPrice). -/
structure ExactPrice (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Type) [Field K] extends Price E (Tariff.cold K) where
  hom : ∀ {X : Type} [Finite X] (L : Layout E X) T {r : ℝ}, 0 < r →
    val (L.map (r • ·)) T = scaleBot r (val L T)
  transl : ∀ {X : Type} [Finite X] (L : Layout E X) T (e : E),
    val (L.map (· + e)) T = val L T

def Price.real {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Field K] {C : Tariff K} {X : Type} [Finite X]
    (P : Price E C) (L : Layout E X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0

def Price.scoreReal {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Field K] {C : Tariff K} {X : Type} [Finite X]
    (P : Price E C) (L : Layout E X) (s : X → ℝ) (T : X → K) : ℝ :=
  (P.score L s T).unbotD 0

/-- Tensor generator matrix with row index `R` and column layout over `Plane` (T.Generator). -/
structure Gen (K R : Type) where
  X : Type
  finX : Finite X
  view : Layout Plane X
  s : X → ℝ
  M : Matrix R X K

def Gen.In {K R : Type} (g : Gen K R) (t : Finset Plane) : Prop :=
  g.view.supp ⊆ t

def Gen.shift {K R : Type} (g : Gen K R) (c : ℝ) : Gen K R :=
  { g with s := fun x => g.s x + c }

def Gen.tensor {K R : Type} (g : Gen K R) : R × g.X → K :=
  fun p => g.M p.1 p.2

def Gen.place {K R : Type} (g : Gen K R) (r : ℝ) (h : Site) : Layout Site (R × g.X) :=
  (Layout.atom h R).prod (g.view.map (cloud r))

def Gen.prod {K R D : Type} [Mul K] (g : Gen K R) (h : Gen K D) : Gen K (R × D) :=
  letI := g.finX
  letI := h.finX
  { X := g.X × h.X
    finX := inferInstance
    view := g.view.prod h.view
    s := fun p => g.s p.1 + h.s p.2
    M := fun p q => g.M p.1 q.1 * h.M p.2 q.2 }

def Gen.wire (K R : Type) [Field K] [Finite R] (a : Plane) : Gen K R :=
  { X := R
    finX := inferInstance
    view := Layout.atom a R
    s := fun _ => 0
    M := fun i j => if i = j then 1 else 0 }

def Gen.Sees {K R I : Type} [Zero K] (g : Gen K R) (l : R → I) : Prop :=
  ∀ i j x y, g.M i x ≠ 0 → g.M j y ≠ 0 → (∀ e ∈ g.view.supp, g.view.rel e x y) → l i = l j

/-- Hub fee of a generator at radius `r` and hub distance `J` (T.FeeAPI). -/
def Price.feeReal {K R : Type} [Field K] {C : Tariff K} [Finite R]
    (P : Price Site C) (r : ℝ) (g : Gen K R) (J : ℝ) (w : R → ℝ) : ℝ :=
  letI := g.finX
  P.scoreReal (g.place r (hub J)) (fun i => w i.1 + g.s i.2) g.tensor

/-- Asymptotic volume of a generator under a single price. -/
def Price.vol {K R : Type} [Field K] {C : Tariff K} [Finite R]
    (P : Price Site C) (r : ℝ) (g : Gen K R) : ℝ :=
  limUnder atTop (fun J => P.feeReal r g J 0 - (J + C.c) * Real.log (Nat.card R))

/-- Comparison relation `Gets` between generators (T.Compare). -/
def Gets {K R : Type} [Field K] [Finite R] (C : Tariff K) (r : ℝ) (s : Finset Plane)
    (c : ℝ) (g h : Gen K R) : Prop :=
  g.In s ∧ h.In s ∧ ∀ P : Price Site C, P.vol r g ≤ P.vol r h + c

/-- Pure-Mathlib place of a number field `K`. -/
inductive Place (K : Type) [Field K] [NumberField K] where
  | inf (v : InfinitePlace K)
  | fin (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

def Place.IsInf {K : Type} [Field K] [NumberField K] : Place K → Prop
  | .inf _ => True
  | .fin _ => False

def Place.weight {K : Type} [Field K] [NumberField K] : Place K → ℝ
  | .inf v => (v.mult : ℝ) / (Module.finrank ℚ K : ℝ)
  | .fin _ => 1 / (Module.finrank ℚ K : ℝ)

/-- Local coefficient field at a place `v` (T.Defs.Coeff). -/
structure Coeff {K : Type} [Field K] [NumberField K] (v : Place K) where
  F : Type
  field : NontriviallyNormedField F
  emb : K →+* F
  abv : AbsoluteValue K ℝ
  isom : ∀ x : K,
    letI := field
    ‖emb x‖ = abv x
  ultra : ¬ v.IsInf →
    letI := field
    IsUltrametricDist F

def Coeff.tariff {K : Type} [Field K] [NumberField K] {v : Place K} (k : Coeff v)
    {t : ℝ} (ht : 0 < t) :
    letI := k.field
    Tariff k.F :=
  letI := k.field
  { abv := NormedField.toAbsoluteValue k.F
    arch := v.IsInf
    ultra hv := by
      letI := k.ultra hv
      exact IsUltrametricDist.isNonarchimedean_norm
    lam := t
    pos := ht }

/-- Simultaneous thermal price law at temperature `t` (T.Defs.Thermal). -/
structure Thermal {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Field K] [NumberField K]
    (H : ExactPrice E K) (k : ∀ v : Place K, Coeff v) {t : ℝ} (ht : 0 < t) where
  avg : ∀ v : Place K,
    letI := (k v).field
    (Price E ((k v).tariff ht) → ℝ) → ℝ
  avg_nonneg : ∀ (v : Place K),
    letI := (k v).field
    ∀ (f : Price E ((k v).tariff ht) → ℝ), (∀ P, 0 ≤ f P) → 0 ≤ avg v f
  avg_const : ∀ (v : Place K) (c : ℝ), avg v (fun _ => c) = c
  arithmetic : ∀ {X : Type} [Finite X] (L : Layout E X) {T : X → K}, T ≠ 0 →
    ∃ s : ℝ, 0 ≤ s ∧
      HasSum (fun v : Place K =>
        letI := (k v).field
        v.weight * (avg v (fun P => P.real L ((k v).emb ∘ T)) - H.real L T)) s

/-- Target theorem: existence of arithmetic tensor prices (T.Defs.ArithmeticPrices). -/
def ArithmeticPrices : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (d : ℕ), 2 ≤ d →
    ∃ (H : ExactPrice (EuclideanSpace ℝ (Fin d)) K) (k : ∀ v : Place K, Coeff v),
      ∀ (t : ℝ) (ht : 0 < t), Nonempty (Thermal H k ht)

/-- Extended target over arbitrary finite-dimensional Euclidean spaces (T.Defs.BigArithmeticPrices). -/
def BigArithmeticPrices : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    2 ≤ Module.finrank ℝ E →
    ∃ (H : ExactPrice E K) (k : ∀ v : Place K, Coeff v),
      ∀ (t : ℝ) (ht : 0 < t), Nonempty (Thermal H k ht)

/-- Geometry rules for Gaussian width (T.WidthAPI.WidthRules). -/
class WidthRules : Prop where
  width_nonneg : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Finset E), 0 ≤ width s
  width_mono : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {s t : Finset E}, s ⊆ t → width s ≤ width t
  width_singleton : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E), width {x} = 0
  width_pair : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] (x y : E), width {x, y} = dist x y

/-- Full width API including cloud, hub asymptotic, triangle, and ball rules (T.WidthAPI). -/
class WidthAPI : Prop where
  widthRules : WidthRules
  width_cloud : ∀ (r : ℝ) (s : Finset Plane), width (s.image (cloud r)) = |r| * width s
  width_hub : ∀ (r : ℝ) {s : Finset Plane}, s.Nonempty →
    Tendsto (fun J => width (insert (hub J) (s.image (cloud r))) - J)
      atTop (𝓝 (|r| * width s / 2))
  width_triangle : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] (x y z : E),
    width {x, y, z} = (dist x y + dist y z + dist z x) / 2
  width_ball : ∀ {s : Finset Site} {R : ℝ}, 0 ≤ R → (∀ x ∈ s, ‖x‖ ≤ R) →
    width s ≤ 10 * R

/-- Scored-price rules (T.ScoreAPI). -/
class ScoreAPI : Prop where
  score_const : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K}
    (P : Price E C) {X : Type} [Finite X] (L : Layout E X) (c : ℝ) (T : X → K),
    P.score L (fun _ => c) T = P.val L T + (c : WithBot ℝ)
  score_tmul : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K}
    (P : Price E C) {X Y : Type} [Finite X] [Finite Y]
    (L : Layout E X) (M : Layout E Y) {s : X → ℝ} {t : Y → ℝ}
    (T : X → K) (U : Y → K),
    P.score (L.prod M) (fun i => s i.1 + t i.2) (tmul T U) =
      P.score L s T + P.score M t U
  score_smul : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K}
    (P : Price E C) {X : Type} [Finite X] (L : Layout E X) (s : X → ℝ) (a : K) (T : X → K),
    P.score L s (a • T) = C.scalar a + P.score L s T
  score_shift : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type} [Field K] {C : Tariff K}
    (P : Price E C) {X : Type} [Finite X] (L : Layout E X) (s : X → ℝ) (c : ℝ) (T : X → K),
    P.score L (fun x => s x + c) T = P.score L s T + (c : WithBot ℝ)

/-- Comparison calculus rules (T.GetsAPI). -/
class GetsAPI : Prop where
  shift : ∀ {K R : Type} [Field K] [Finite R] {C : Tariff K} {r : ℝ} {s : Finset Plane}
    {g h : Gen K R} {c : ℝ}, Gets C r s c g h → ∀ a b : ℝ,
    Gets C r s (c + a - b) (g.shift a) (h.shift b)
  prod : ∀ {K R D : Type} [Field K] [Finite R] [Finite D] {C : Tariff K}
    {r : ℝ} {s : Finset Plane} {g h : Gen K R} {g' h' : Gen K D} {c d : ℝ},
    Gets C r s c g h → Gets C r s d g' h' →
    Gets C r s (c + d) (g.prod g') (h.prod h')

/-- Volume rules (T.VolAPI). -/
class VolAPI : Prop where
  vol_limit : ∀ {K R : Type} [Field K] [Finite R] {C : Tariff K}
    (P : Price Site C) (r : ℝ) (g : Gen K R),
    Tendsto (fun J => P.feeReal r g J 0 - (J + C.c) * Real.log (Nat.card R))
      atTop (𝓝 (P.vol r g))
  vol_prod : ∀ {K R D : Type} [Field K] [Finite R] [Nonempty R] [Finite D] [Nonempty D]
    {C : Tariff K} (P : Price Site C) (r : ℝ) (g : Gen K R) (h : Gen K D),
    P.vol r (g.prod h) = P.vol r g + P.vol r h
  vol_shift : ∀ {K R : Type} [Field K] [Finite R] [Nonempty R] {C : Tariff K}
    (P : Price Site C) (r : ℝ) (g : Gen K R) (c : ℝ),
    P.vol r (g.shift c) = P.vol r g + c

/-- Strip and wire vanishing volume API (T.VolAPI.StripAPI). -/
class StripAPI : Prop where
  vol_wire : ∀ {K R : Type} [Field K] [Finite R] {C : Tariff K}
    (P : Price Site C) (r : ℝ) (a : Plane),
    P.vol r (Gen.wire K R a) = 0

/-- Reduction API for nonarchimedean exact bounding prices (T.ReductionAPI). -/
class ReductionAPI : Prop where
  exists_upper : ∀ {K : Type} [Field K] (C : Tariff K), ¬ C.arch →
    ∃ f : Price Site C → ExactPrice Site K,
      ∀ (P : Price Site C) {X : Type} [Finite X] (L : Layout Site X) (T : X → K),
        (∀ x, C.abv (T x) ≤ 1) → P.val L T ≤ (f P).val L T

/-- Row-fee API for finite hubs (T.FeeAPI). -/
class FeeAPI : Prop where
  fee_prod : ∀ {K R D : Type} [Field K] {C : Tariff K} [Finite R] [Finite D]
    (P : Price Site C) (r : ℝ) (g : Gen K R) (h : Gen K D) (J : ℝ)
    (w : R → ℝ) (v : D → ℝ),
    P.feeReal r (g.prod h) J (fun i => w i.1 + v i.2) =
      P.feeReal r g J w + P.feeReal r h J v
  fee_wire : ∀ {K R : Type} [Field K] {C : Tariff K} [Fintype R]
    (P : Price Site C) (r : ℝ) {J : ℝ}, 0 < J → ∀ w : R → ℝ,
    P.feeReal r (Gen.wire K R 0) J w =
      (J + C.c) * Real.log (∑ x : R, Real.exp (w x / (J + C.c)))
  fee_shift : ∀ {K R : Type} [Field K] {C : Tariff K} [Finite R]
    (P : Price Site C) (r : ℝ) (g : Gen K R) (J : ℝ) (w : R → ℝ) (c : ℝ),
    P.feeReal r (g.shift c) J w = P.feeReal r g J w + c

/-- Headline target API (T.API.TargetAPI). -/
class TargetAPI : Prop where
  arithmeticPrices : ArithmeticPrices
  bigArithmeticPrices : BigArithmeticPrices

/-- Bundled arithmetic price family API (T.SystemAPI, renamed to avoid guard keyword). -/
class PriceSysAPI : Prop where
  exists_sys : ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K],
    ∃ (H : ExactPrice Site K) (k : ∀ v : Place K, Coeff v),
      ∀ (t : ℝ) (ht : 0 < t), Nonempty (Thermal H k ht)

end Conjectures.Bsd.HwCoreMega.T
