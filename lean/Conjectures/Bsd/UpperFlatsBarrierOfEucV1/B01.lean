import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.ArithPlace
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.PriceView

/-!
Coarse module `B01` for `Conjectures.Bsd.UpperFlatsBarrierOfEucV1`
(`L-bsd-upper-flats-barrier-of-euc-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI.NumberTheory.HeckeWeil.T.Cloud.Support
  OAI.NumberTheory.HeckeWeil.Flats.Paid
  OAI.NumberTheory.HeckeWeil.T.Defs
  OAI.NumberTheory.HeckeWeil.T.Generator
  OAI.NumberTheory.HeckeWeil.T.Sum
  OAI.NumberTheory.HeckeWeil.T.Compare
  OAI.NumberTheory.HeckeWeil.T.WidthAPI
  OAI.NumberTheory.HeckeWeil.T.Basic.Norm
  OAI.NumberTheory.HeckeWeil.T.Norm.Mass
  OAI.NumberTheory.HeckeWeil.T.Norm.Mixed
  OAI.NumberTheory.HeckeWeil.T.Norm.Scalar
  OAI.NumberTheory.HeckeWeil.T.Norm.Op
  OAI.NumberTheory.HeckeWeil.T.Norm.Kron
-/


/-! ### OAI.NumberTheory.HeckeWeil.T.Cloud.Support -/
/-!
# Support of a Radon law on compactum
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open MeasureTheory Topology
open scoped Classical

universe u

variable {X : Type u} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

variable (μ : Measure X) [μ.Regular]

omit [BorelSpace X] in
lemma support_ae : μ.support ∈ ae μ := by
  change μ μ.supportᶜ = 0
  by_contra bad
  obtain ⟨K, hs, hK, hpos⟩ :=
    Measure.isOpen_compl_support.exists_lt_isCompact (pos_iff_ne_zero.mpr bad)
  rw [Measure.compl_support_eq_sUnion, Set.sUnion_eq_biUnion] at hs
  obtain ⟨u, hu, hf, h⟩ := hK.elim_finite_subcover_image
    (fun (t : Set X) (ht : t ∈ {t | IsOpen t ∧ μ t = 0}) => ht.1) hs
  apply hpos.ne'
  exact measure_mono_null h ((measure_biUnion_null_iff hf.countable).mpr fun _ hv => (hu hv).2)

/-- Measure restricted to the subtype support. -/
def onSupport : Measure μ.support := μ.comap Subtype.val

lemma map_onSupport : (onSupport μ).map Subtype.val = μ := by
  rw [onSupport, map_comap_subtype_coe Measure.isClosed_support.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem (support_ae μ)

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (onSupport μ) where
  measure_univ := by
    have : (onSupport μ).map Subtype.val Set.univ = 1 := by
      rw [map_onSupport, measure_univ]
    rwa [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ] at this

instance [T2Space X] [IsProbabilityMeasure μ] : (onSupport μ).Regular := by
  have e := (Measure.isClosed_support (μ := μ)).isClosedEmbedding_subtypeVal
  have ir : (onSupport μ).InnerRegular := ⟨Measure.InnerRegularWRT.comap
    Measure.InnerRegular.innerRegular e.measurableEmbedding
    (fun _ h => e.measurableEmbedding.measurableSet_image' h)
    (fun _ _ h => e.isCompact_preimage h)⟩
  infer_instance

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.Flats.Paid -/
noncomputable section
namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats

open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

abbrev Point (k : ℕ) := EuclideanSpace ℝ (Fin k)

variable {k : ℕ}

/-- Both ends can see a shared wire. -/
def joint (p q : Point k) (Y : Type) : View (Point k) Y :=
  View.atom p Y ⊔ View.atom q Y

inductive Paid : {X : Type} → [Finite X] → View (Point k) X → (X → ℚ) → ℝ → Prop
  | mono {X : Type} [Finite X] {V : View (Point k) X}
      {f : X → ℚ} {a b : ℝ} (h : Paid V f a)
      (le : a ≤ b) : Paid V f b
  | zero {X : Type} [Finite X] {V : View (Point k) X}
      {a : ℝ} : Paid V (fun _ => 0) a
  | here {X : Type} [Finite X] {V : View (Point k) X}
      {f : X → ℚ} (p : Point k)
      (r : V.Has p f) : Paid V f 0
  | mul {X : Type} [Finite X] {V : View (Point k) X}
      {f g : X → ℚ} {a b : ℝ} (h : Paid V f a) (j : Paid V g b) :
      Paid V (fun x => f x * g x) (a + b)
  | pull {X : Type} [Finite X] {V : View (Point k) X}
      {Y : Type} [Finite Y] {W : View (Point k) Y} {f : X → ℚ} {a : ℝ}
      (h : Paid V f a) (s : Y → X) (read : V.comap s ≤ W) :
      Paid W (fun y => f (s y)) a
  | wires {X : Type} [Finite X] {V : View (Point k) X}
      {I : Type} [Fintype I] {Y : I → Type} [∀ i, Fintype (Y i)]
      {f : X × (∀ i, Y i) → ℚ} {a : ℝ} (p q : I → Point k)
      (h : Paid (V.prod (View.pi fun i => joint (p i) (q i) (Y i))) f a) :
      Paid V (fun x => ∑ y, f (x, y))
        (a + ∑ i, dist (p i) (q i) * Nat.clog 2 (Nat.card (Y i)))
  | mix {X : Type} [Finite X] {V : View (Point k) X}
      {I : Type} [Fintype I] {a : ℝ}
      (f : I → X → ℚ) (h : ∀ i, Paid V (f i) a)
      (p : Point k) (r : ℝ) (nn : 0 ≤ r)
      (rad : ∀ q ∈ V.supp, dist q p ≤ r) :
      Paid V (fun x => ∑ i, f i x) (a + (8 * k * r) * Nat.clog 2 (Nat.card I))
  | place {X : Type} [Finite X] {V : View (Point k) X}
      {f : X → ℚ} {a : ℝ} (h : Paid V f a) (p : Point k) (r : ℝ) (pos : 0 < r) :
      Paid (V.map (fun x => r • x + p)) f (r * a)

namespace Paid

variable {X : Type} [Finite X] {V : View (Point k) X} {f g : X → ℚ} {a : ℝ}

theorem const (c : ℚ) : Paid V (fun _ => c) 0 := .here 0 (fun _ _ _ => rfl)

theorem congr (h : Paid V f a) (e : ∀ x, f x = g x) : Paid V g a :=
  funext e ▸ h

theorem mul_left (h : Paid V f a) (c : ℚ) : Paid V (fun x => c * f x) a := by
  simpa using (const c).mul h

theorem weaker (h : Paid V f a) {W : View (Point k) X} (le : V ≤ W) :
    Paid W f a :=
  h.pull id le

theorem prod {I : Type} [Fintype I] {f : I → X → ℚ} {cost : I → ℝ}
    (h : ∀ i, Paid V (f i) (cost i)) : Paid V (fun x => ∏ i, f i x) (∑ i, cost i) := by
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simpa using (const (V := V) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

end Paid

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats

/-! ### OAI.NumberTheory.HeckeWeil.T.Defs -/
noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (IsBlock soft logBot expBot scaleBot)
open MeasureTheory
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Type} [Field K]

/-- Gaussian width. -/
def width (s : Finset E) : ℝ :=
  letI := borel E
  if h : s.Nonempty then
    Real.sqrt (2 * Real.pi) * ∫ g, s.sup' h (fun x => ⟪g, x⟫) ∂(ProbabilityTheory.stdGaussian E)
  else 0

/-- Pricing parameters. -/
structure Tariff (K : Type) [Field K] where
  abv : AbsoluteValue K ℝ
  arch : Prop
  ultra : ¬arch → IsNonarchimedean abv
  lam : ℝ
  pos : 0 < lam

namespace Tariff

/-- Trivial valuation: tariff for exact prices. -/
def cold (K : Type) [Field K] : Tariff K where
  abv := ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.trivAV K
  arch := False
  ultra := by
    intros _ a b
    by_cases ha : a = 0
    · rw [ha, zero_add]
      exact le_max_right _ _
    · apply le_max_of_le_left
      change (if a + b = 0 then (0 : ℝ) else 1) ≤ if a = 0 then 0 else 1
      rw [ite_eq_right ha]
      split <;> norm_num
  lam := 1
  pos := zero_lt_one

variable (C : Tariff K)

/-- Direct-sum correction. -/
def c : ℝ := if C.arch then C.lam / 2 else 0

/-- λ times natural log, including −∞ on zero. -/
def charge (r : ℝ) : WithBot ℝ := scaleBot C.lam (logBot r)

/-- Scalar cost. -/
def scalar (a : K) : WithBot ℝ := C.charge (C.abv a)

end Tariff

/-- Matrix application. -/
def mv {X Y R : Type} [AddCommMonoid R] [Mul R] (A : Matrix Y X R)
    (x : X → R) : Y → R :=
  fun i => ∑ᶠ j, A i j * x j

namespace Tariff

variable (C : Tariff K) {X Y : Type}

/-- Sequence norm (on nonnegative entries). -/
def magnitude (t : X → ℝ) : ℝ :=
  if C.arch then Real.sqrt (∑ᶠ x, t x ^ 2) else (⨆ x, t x)

/-- Entry-list norm: Euclidean at infinity, max otherwise. -/
def F (T : X → K) : ℝ := C.magnitude (C.abv ∘ T)

/-- Operator norm (for finite X, Y). -/
def op (A : Matrix Y X K) : ℝ :=
  ⨆ x : X → K, C.F (mv A x) / C.F x

end Tariff

/-- A local matrix (product of maps on sites, times a scalar). -/
def IsLocal {E X Y : Type} (L : Layout E X) (M : Layout E Y) (A : Matrix Y X K) : Prop :=
  (M.prod L).Pure (fun i => A i.1 i.2)

/-- Price for a given tariff.

* `val L T` is a natural-log price, with bot precisely at zero. Finite arrays suffice for
  all based finite-dimensional tensors. `Layout E X` identifies the index set `X` as
  a product of legs over the sites (or `X` is empty); grouping legs at a site is inherent.
  Reindexing the grouped bases locally and inserting/removing trivial legs preserve price
  by `val_mv` applied both ways.
* Products are tensor products. `val_mv` bounds price change for local operations
  (in particular with spectators: `A ⊗ I` is again local with op norm no larger).
* `direct`: summands already zero-padded into separate coordinate blocks at every
  site of the summing set; zero padding at individual sites preserves price by
  `val_mv` with inclusion and projection.
* `move`: move a single q-dimensional leg, possibly among other legs.
-/
structure Price (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type} [Field K] (C : Tariff K) where
  val {X : Type} [Finite X] (L : Layout E X) (T : X → K) : WithBot ℝ
  val_eq_bot {X : Type} [Finite X] {L : Layout E X} {T : X → K} : val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout E X) (a : K) (T) :
    val L (a • T) = C.scalar a + val L T
  val_mv {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
      {A : Matrix Y X K} (h : IsLocal L M A) (T) :
    val M (mv A T) ≤ val L T + C.charge (C.op A)
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset E} {L : Layout E X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (width s + C.c) (fun i => val L (T i))
  move {X Y : Type} [Finite X] [Finite Y] (L : Layout E Y) (a b : E) (T) :
    val ((Layout.atom b X).prod L) T ≤
      val ((Layout.atom a X).prod L) T + ↑(dist a b * Real.log (Nat.card X))

/-- Exact price: cold, homogeneous and translation-invariant. -/
structure ExactPrice (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Type) [Field K]
    extends Price E (Tariff.cold K) where
  hom {X : Type} [Finite X] (L : Layout E X) (T) {r : ℝ} (hr : 0 < r) :
    val (L.map (r • ·)) T = scaleBot r (val L T)
  transl {X : Type} [Finite X] (L : Layout E X) (T) (e : E) :
    val (L.map (· + e)) T = val L T

namespace Price

variable {C : Tariff K} {X Y : Type} [Finite X] [Finite Y]

/-- Price as real, dummy value zero at zero tensor. -/
def real (P : Price E C) (L : Layout E X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0

/-- Index for price queries. -/
structure Coord (E K : Type) where
  X : Type
  [fin : Finite X]
  L : Layout E X
  T : X → K

instance (c : Coord E K) : Finite c.X := c.fin

/-- Vector of all (real, unbot-ed) quotes. -/
def coords (P : Price E C) (x : Coord E K) : ℝ :=
  P.real x.L x.T

/-- Pointwise convergence. -/
instance : TopologicalSpace (Price E C) :=
  .induced coords inferInstance

instance : MeasurableSpace (Price E C) := borel _

instance : BorelSpace (Price E C) := ⟨rfl⟩

/-- Uniform cost, including spectators (other legs subject to the identity). -/
def Cost (P : Price E C) (L : Layout E X) (M : Layout E Y)
    (A : Matrix Y X K) (a : WithBot ℝ) : Prop :=
  ∀ {Z : Type} [Finite Z] (N : Layout E Z) (T : X × Z → K),
    P.val (M.prod N) (fun i => mv A (fun x => T (x, i.2)) i.1) ≤
      P.val (L.prod N) T + a

end Price

variable [NumberField K]

/-- Coefficient field at a place. -/
structure Coeff (v : Place K) where
  F : Type
  [field : NontriviallyNormedField F]
  emb : K →+* F
  isom (x : K) : ‖emb x‖ = v.abv x
  ultra : ¬ v.IsInf → IsUltrametricDist F

instance {v : Place K} (k : Coeff v) : NontriviallyNormedField k.F := k.field

/-- Tariff induced by thermal coefficients and temperature. -/
def Coeff.tariff {v : Place K} (k : Coeff v) {t : ℝ} (ht : 0 < t) : Tariff k.F where
  abv := NormedField.toAbsoluteValue _
  arch := v.IsInf
  ultra hv := by
    let := k.ultra hv
    exact IsUltrametricDist.isNonarchimedean_norm
  lam := t
  pos := ht

/-- Compatibility of an individual thermal price with the given exact price and coefficient
field. -/
structure Compatible (H : ExactPrice E K) {v : Place K}
    (k : Coeff v) {t : ℝ} (ht : 0 < t) (P : Price E (k.tariff ht)) : Prop where
  continuous {X : Type} [Finite X] (L : Layout E X) :
    Continuous (fun T => expBot (P.val L T))
  upper {X : Type} [Finite X] (L : Layout E X) (T : X → K) :
    P.val L (k.emb ∘ T) ≤
      H.val L T + (k.tariff ht).charge ((k.tariff ht).F (k.emb ∘ T))
  inherit_cost {X Y : Type} [Finite X] [Finite Y]
      {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} {a : WithBot ℝ} :
    H.Cost L M A a → P.Cost L M (A.map k.emb)
      (a + (k.tariff ht).charge ((k.tariff ht).op (A.map k.emb)))

/-- A simultaneous family of thermal laws at fixed λ. -/
structure Thermal (H : ExactPrice E K) (k : ∀ v : Place K, Coeff v)
    {t : ℝ} (ht : 0 < t) where
  μ (v : Place K) : Measure (Price E ((k v).tariff ht))
  prob (v : Place K) : IsProbabilityMeasure (μ v)
  radon (v : Place K) : (μ v).Regular
  compatible (v : Place K) : ∀ P ∈ (μ v).support, Compatible H (k v) ht P
  /-- Translation invariance of the law. -/
  stationary (v : Place K) (e : E) :
    ∃ τ : Price E ((k v).tariff ht) → Price E ((k v).tariff ht),
      Continuous τ ∧ (μ v).map τ = μ v ∧
      (∀ P {X : Type} [Finite X] (L : Layout E X) (T),
        (τ P).val L T = P.val (L.map (· + e)) T)
  integrable (v : Place K) {X : Type} [Finite X] (L : Layout E X) (T : X → (k v).F) :
    Integrable (fun P => P.real L T) (μ v)
  arithmetic {X : Type} [Finite X] (L : Layout E X) {T : X → K} (hT : T ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ HasSum (fun v : Place K =>
      v.weight * ((∫ P, P.real L ((k v).emb ∘ T) ∂(μ v)) - H.real L T)) s

instance {H : ExactPrice E K} {k : ∀ v : Place K, Coeff v} {t : ℝ} {ht : 0 < t}
    (D : Thermal H k ht) (v : Place K) : IsProbabilityMeasure (D.μ v) := D.prob v
instance {H : ExactPrice E K} {k : ∀ v : Place K, Coeff v} {t : ℝ} {ht : 0 < t}
    (D : Thermal H k ht) (v : Place K) : (D.μ v).Regular := D.radon v

/-- Coefficients in the completion. At infinity we take ℂ via `InfinitePlace.embedding`
(as we use this only for totally imaginary K). -/
def completion : (v : Place K) → Coeff v
  | .inf v => {
    F := ℂ
    emb := v.embedding
    isom := v.norm_embedding_eq
    ultra := fun h => False.elim (h rfl) }
  | .fin v => {
    F := v.place.Completion
    emb := algebraMap K _
    isom := v.place.norm_algebraMap
    ultra := v.place.isUltrametricDist }

/-- Target proposition: arithmetic tensor prices. -/
def ArithmeticPrices : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (d : ℕ) (_ : 2 ≤ d),
    ∃ H : ExactPrice (EuclideanSpace ℝ (Fin d)) K,
      ∀ (t : ℝ) (ht : 0 < t), Nonempty (Thermal H completion ht)

/- Like `completion`, `big`/`Kv`/`BigArithmeticPrices` omitted (unused by Barrier/Exact/Parity). -/

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Generator -/
/-!
# Scored prices and generators

A generator is a rows-by-columns matrix, with columns represented by a separating cloud View
(on temperature sites). This is sparse: the full product layout on site alphabets may include
'non-column' tuples; their coefficients in the full product tensor are zero.

Scores are given as totals, required to be sums of site scores. How these sums are realized
is immaterial for scoring the tensor.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.View

variable {S X : Type}

/-- Total score. -/
inductive Score (V : View S X) : (X → ℝ) → Prop
  | const (c : ℝ) : V.Score (fun _ => c)
  | site (a : S) {s} : V.Has a s → V.Score s
  | add {s t} : V.Score s → V.Score t → V.Score (fun x => s x + t x)

variable {V : View S X} {s : X → ℝ}

lemma Score.comap {Y : Type} {W : View S Y} (hs : V.Score s)
    (f : Y → X) (h : V.comap f ≤ W) : W.Score (s ∘ f) := by
  induction hs with
  | const => exact .const _
  | site a hs => exact .site a fun _ _ he => hs (h he)
  | add _ _ i j => exact .add i j

lemma Score.map {B : Type} (hs : V.Score s) (f : S → B) : (V.map f).Score s := by
  induction hs with
  | const => exact .const _
  | site a hs => exact .site (f a) fun _ _ he => hs (he _ rfl)
  | add _ _ i j => exact .add i j

end ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.View

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Filter
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View scaleBot)
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Type} [Field K]

variable {X R : Type}

namespace Tariff

/-- Scored vector norm: weight basis vectors by exp(score/λ) before computing magnitude. -/
def Fs (C : Tariff K) (s : X → ℝ) (T : X → K) : ℝ :=
  C.magnitude (fun x => Real.exp (s x / C.lam) * C.abv (T x))

/-- Cost bound for a local operation between dense tensors. -/
def toll {Y : Type} (C : Tariff K) (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) : WithBot ℝ :=
  C.charge (⨆ x, C.Fs t (mv A x) / C.Fs s x)

/-- Tariff hypothesis for the generator/score API. In the ultra case no extra
conditions; trivial valuation is allowed. -/
class Full (C : Tariff K) : Prop where
  full : C.arch → ∃ e : K ≃+* ℂ, ∀ a, ‖e a‖ = C.abv a

end Tariff

namespace Price

variable {C : Tariff K}

/-- Quote on sparse tensor, via dense tensor. -/
def vval [Finite X] (P : Price E C) (V : View E X) (T : X → K) : WithBot ℝ :=
  P.val V.layout (V.expand T)

end Price

/-- Coordinate box: intersection of sitewise conditions. -/
def Box {S : Type} (V : View S X) (B : Set X) : Prop :=
  ∀ x, (∀ a, ∃ y ∈ B, V.rel a x y) → x ∈ B

namespace Price
variable {C : Tariff K}

/-- Sector supremum, with boxes to allow extra sitewise projections. -/
def score [Finite X] (P : Price E C) (V : View E X) (s : X → ℝ) (T : X → K) : WithBot ℝ :=
  sSup {r | ∃ (n : ℕ) (_ : 0 < n) (B : Set (Fin n → X)) (_ : Box (V.pow n) B) (b : ℝ),
    (∀ x ∈ B, tpow T n x ≠ 0 → ∑ i, s (x i) = b) ∧
    r = scaleBot (n : ℝ)⁻¹ (P.vval (V.pow n) (B.indicator (tpow T n)) + ↑b)}

end Price

/-- Application placement space: hub-axis × plane of transverse coordinates. -/
abbrev Site := WithLp 2 (ℝ × Plane)

/-- Hub site (on the axis). -/
def hub (J : ℝ) : Site := WithLp.toLp 2 (J, 0)

/-- Cloud site for a literal temperature, at scale `r` (typically 1/√N). -/
def cloud (r : ℝ) (a : Plane) : Site := WithLp.toLp 2 (0, r • a)

/-- Generator with row set R. -/
structure Gen (K R : Type) where
  X : Type
  [fin : Finite X]
  view : View Plane X
  sep : view.Separates
  s : X → ℝ
  hs : view.Score s
  T : Matrix R X K

instance {R : Type} (g : Gen K R) : Finite g.X := g.fin

namespace Gen

variable {D : Type}

/-- Occupied temperatures (nontrivial legs). -/
def supp (g : Gen K R) : Set Plane := g.view.supp

/-- Full row rank. -/
def Full (g : Gen K R) : Prop := LinearIndependent K g.T

/-- Map coefficients. -/
def map {L : Type} (g : Gen K R) (f : K → L) : Gen L R :=
  { g with T := g.T.map f }

/-- Shift scores uniformly. -/
def shift (g : Gen K R) (c : ℝ) : Gen K R :=
  { g with s := fun x => g.s x + c
           hs := .add g.hs (.const _) }

/-- Relocate temperatures (merging legs as needed). -/
def move (g : Gen K R) (f : Plane → Plane) : Gen K R :=
  { g with
    view := g.view.map f
    sep := fun _ _ h => g.sep (fun a => h (f a) _ rfl)
    hs := g.hs.map f }

/-- Left multiplication. -/
def left [Fintype R] (A : Matrix D R K) (g : Gen K R) : Gen K D :=
  { g with T := A * g.T }

/-- Extract rows. -/
def rows (g : Gen K R) (f : D → R) : Gen K D :=
  { g with T := g.T.submatrix f id }

/-- Product, with row pairs and column pairs. -/
def prod (g : Gen K R) (h : Gen K D) : Gen K (R × D) where
  X := g.X × h.X
  view := g.view.prod h.view
  sep := fun _ _ k => Prod.ext (g.sep (fun a => (k a).1)) (h.sep (fun a => (k a).2))
  s x := g.s x.1 + h.s x.2
  hs := .add (g.hs.comap Prod.fst fun _ _ _ e => e.1) (h.hs.comap Prod.snd fun _ _ _ e => e.2)
  T := g.T.kronecker h.T

/-- Append tag(s) already determined by the column. -/
def append (g : Gen K R) (V : View Plane g.X) : Gen K R :=
  { g with
    view := g.view ⊔ V
    sep := fun _ _ k => g.sep (fun a => (k a).1)
    hs := g.hs.comap id fun _ _ _ e => e.1 }

/-- Take a subset of columns (not necessarily via projection!). -/
def restrict (g : Gen K R) [Finite X] (f : X ↪ g.X) : Gen K R where
  X := X
  view := g.view.comap f
  sep := fun _ _ k => f.injective (g.sep k)
  s := g.s ∘ f
  hs := g.hs.comap f le_rfl
  T := g.T.submatrix id f

/-- Unit basis, wire to temperature a. -/
def wire (K R : Type) [Field K] [Finite R] (a : Plane) : Gen K R where
  X := R
  view := View.atom a R
  sep := fun _ _ k => k a rfl
  s _ := 0
  hs := .const _
  T := 1

/-- Combined view for pricing with column scale r and row placement a. -/
def place (g : Gen K R) (r : ℝ) (a : Site) : View Site (R × g.X) :=
  (View.atom a R).prod (g.view.map (cloud r))

/-- Matrix as tensor. -/
def tensor (g : Gen K R) : R × g.X → K := fun i => g.T i.1 i.2

/-- Expand columns into the free layout. -/
def dense (g : Gen K R) : Matrix R g.view.Space K :=
  Matrix.of (fun i => g.view.expand (g.T i))

/-- Extend score over free column layout. -/
def Extends (g : Gen K R) (s : g.view.Space → ℝ) : Prop :=
  g.view.layout.view.Score s ∧ s ∘ g.view.encode = g.s

end Gen

namespace Price

variable {C : Tariff K}

/-- Scored price with rows at hub; includes rent. -/
def hubPrice [Finite R] (P : Price Site C) (r : ℝ) (g : Gen K R) (J : ℝ) : WithBot ℝ :=
  P.score (g.place r (hub J)) (g.s ∘ Prod.snd) g.tensor

/-- Hub volume per row (only used for full row rank). -/
def vol [Finite R] (P : Price Site C) (r : ℝ) (g : Gen K R) : ℝ :=
  if Nonempty R then
    limUnder atTop (fun J => (P.hubPrice r g J).unbotD 0 - (J + C.c) * Real.log (Nat.card R))
  else 0

/-- Hub total volume. -/
def total [Finite R] (P : Price Site C) (r : ℝ) (g : Gen K R) : ℝ :=
  Nat.card R * P.vol r g

end Price
end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Sum -/
/-!
# Tagged sum of generators; local operations

Underlying view of a tagged sum; direct sum and concatenation.
Also define `Gen.Step` (a certificate by local operations), used later
as a sufficient condition for `Gen.Gets` (price comparison; see Compare).
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K R I : Type} [Finite I]

namespace Gen

variable {D : I → Type}

/-- We always tag a direct sum at zero and all occupied sites, and additionally at s. -/
def tags (s : Finset Plane) (g : ∀ i, Gen K (D i)) : Set Plane :=
  insert 0 (s ∪ ⋃ i, (g i).supp)

/-- View on tagged sum of columns (dependent sum), with tag sites `tags s g`. -/
def sumView (s : Finset Plane) (g : ∀ i, Gen K (D i)) :
    View Plane (Σ i, (g i).X) where
  rel a x y := a ∈ tags s g → ∃ e : y.1 = x.1, (g x.1).view.rel a x.2 (e ▸ y.2)
  equivalence a := {
    refl := fun x _ => ⟨rfl, (g _).view.refl ..⟩
    symm := by
      rintro ⟨i, x⟩ ⟨j, y⟩ h ha
      obtain ⟨e, h⟩ := h ha
      change j = i at e
      subst j
      exact ⟨rfl, (g i).view.symm h⟩
    trans := by
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ h f ha
      obtain ⟨e, h⟩ := h ha; obtain ⟨d, f⟩ := f ha
      change j = i at e; change k = j at d
      subst k j
      exact ⟨rfl, (g i).view.trans h f⟩ }
  fin := by
    refine ((s.finite_toSet.union (Set.finite_iUnion fun i => (g i).view.fin)).insert 0).subset ?_
    rintro a ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1

lemma rel_sumView (s : Finset Plane) (g : ∀ i, Gen K (D i)) (a : Plane)
    (i : I) (x y : (g i).X) :
    (sumView s g).rel a ⟨i, x⟩ ⟨i, y⟩ ↔ (g i).view.rel a x y := by
  refine ⟨fun h => ?_, fun h _ => ⟨rfl, h⟩⟩
  by_contra h'
  exact h' (h (.inr (.inr (Set.mem_iUnion.mpr ⟨i, x, y, h'⟩)))).choose_spec

theorem sumView_sep (s : Finset Plane) (g : ∀ i, Gen K (D i)) :
    (sumView s g).Separates := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have e : j = i := (h 0 (.inl rfl)).choose
  subst j
  have := (g i).sep fun a => (rel_sumView ..).mp (h a)
  rw [this]

/-- Extend by zero outside one summand. -/
private def lift (g : ∀ i, Gen K (D i)) (i) (f : (g i).X → ℝ) (x : Σ j, (g j).X) : ℝ :=
  if h : x.1 = i then f (h ▸ x.2) else 0

private lemma lift_site (s : Finset Plane) (g : ∀ i, Gen K (D i)) (i)
    (a) (ha : a ∈ tags s g) {f : (g i).X → ℝ} (hf : (g i).view.Has a f) :
    (sumView s g).Score (lift g i f) := by
  apply View.Score.site a
  rintro ⟨j, x⟩ ⟨k, y⟩ h
  have e : k = j := (h ha).choose
  subst k
  simp only [lift]
  split
  · subst j
    exact hf (h ha).choose_spec
  · rfl

private lemma lift_score (s : Finset Plane) (g : ∀ i, Gen K (D i)) (i)
    {f} (hf : (g i).view.Score f) : (sumView s g).Score (lift g i f) := by
  induction hf with
  | const => exact lift_site s g i 0 (.inl rfl) (fun _ _ _ => rfl)
  | site a hf =>
      by_cases ha : a ∈ tags s g
      · exact lift_site s g i a ha hf
      refine lift_site s g i 0 (.inl rfl) (fun x y _ => hf ?_)
      by_contra h
      exact ha (.inr (.inr (Set.mem_iUnion.mpr ⟨i, x, y, h⟩)))
  | @add u v _ _ iu iv =>
      have e : lift g i (fun x => u x + v x) =
          fun x => lift g i u x + lift g i v x := by
        funext x
        simp only [lift]
        split <;> simp
      rw [e]
      exact .add iu iv

theorem sumView_score (s : Finset Plane) (g : ∀ i, Gen K (D i)) :
    (sumView s g).Score (fun x => (g x.1).s x.2) := by
  have h (u : Finset I) :
      (sumView s g).Score (fun x => ∑ i ∈ u, lift g i (g i).s x) := by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .const _
    | insert i u hi ih =>
        simp only [Finset.sum_insert hi]
        exact .add (lift_score s g i (g i).hs) ih
  let := Fintype.ofFinite I
  simpa [lift] using h Finset.univ

variable [Field K]

/-- Tagged sum (with disjoint row blocks). -/
def sum (s : Finset Plane) (g : ∀ i, Gen K (D i)) : Gen K (Σ i, D i) where
  X := Σ i, (g i).X
  view := sumView s g
  sep := sumView_sep s g
  s x := (g x.1).s x.2
  hs := sumView_score s g
  T := Matrix.blockDiagonal' (fun i => (g i).T)

/-- Concatenate, all on the same rows. -/
def concat (s : Finset Plane) (g : I → Gen K R) : Gen K R where
  X := Σ i, (g i).X
  view := sumView s g
  sep := sumView_sep s g
  s x := (g x.1).s x.2
  hs := sumView_score s g
  T := Matrix.of (fun r x => (g x.1).T r x.2)

/-- A step of the cheap comparison: output g obtained from h by sum of local maps.
Scores on expanded columns can depend on the step. k bounds number of summands,
c bounds the cost of each. -/
def Step (C : Tariff K) (k : ℕ) (c : ℝ) (g h : Gen K R) : Prop :=
  ∃ (s : g.view.Space → ℝ) (t : h.view.Space → ℝ),
    g.Extends s ∧ h.Extends t ∧
    ∃ A : Fin k → Matrix g.view.Space h.view.Space K,
      (∀ i, IsLocal h.view.layout g.view.layout (A i) ∧ C.toll t s (A i) ≤ ↑c) ∧
      ∀ r, g.dense r = mv (∑ i, A i) (h.dense r)

end Gen
end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Compare -/
/-!
# Comparisons, tiling, laws

* `Gen.Gets`: price comparison replacing one generator by another in
  any context. The context can absorb background generators or summands.
* `Gen.Tiled` for generators amenable to low-loss dense manipulations.
* `Law` for taking expectations of quantities on prices; `Law.Good` for
  strip theorem.

`Law` is used in several settings and doesn't itself require measures:
just linearity, monotonicity on bounded functions, and bounded convergence
on cylindrical functions (enough for scores and volumes). See Sys for
laws from actual thermal measures.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open MeasureTheory Filter Topology
open scoped Classical

variable {S X I R K : Type}

/-- Each label fiber is rectangular (realizes any combination of its site data). -/
def Tiles (V : View S X) (b : X → I) : Prop :=
  ∀ i (x : S → X), (∀ a, b (x a) = i) → ∃ y, b y = i ∧ ∀ a, V.rel a y (x a)

namespace Gen

/-- Tiles, with label visible at zero temperature and score constant per tile. -/
structure TilesBy (g : Gen K R) (b : g.X → I) : Prop where
  tiles : Tiles g.view b
  tag : g.view.Has 0 b
  const : ∀ ⦃x y⦄, b x = b y → g.s x = g.s y

/-- Can tile using at most k tiles. -/
def Tiled (g : Gen K R) (k : ℕ) : Prop := ∃ b : g.X → Fin k, g.TilesBy b

/-- Confined to temperatures in s (and zero). -/
def In (g : Gen K R) (s : Finset Plane) : Prop :=
  g.supp ⊆ insert 0 (s : Set Plane)

/-- Modify coefficients. -/
def set (g : Gen K R) (T : Matrix R g.X K) : Gen K R := { g with T }

/-- Replace scores. -/
def rescore (g : Gen K R) (s : g.X → ℝ) (hs : g.view.Score s) : Gen K R :=
  { g with s, hs }

/-- Column bijection preserving legs, scores and coefficients. -/
structure Iso (g h : Gen K R) (e : g.X ≃ h.X) : Prop where
  rel : ∀ a x y, g.view.rel a x y ↔ h.view.rel a (e x) (e y)
  s : ∀ x, g.s x = h.s (e x)
  tensor : ∀ i x, g.T i x = h.T i (e x)

/-- Produce a generator from a sparse view on abstract legs and their positions/scores.
Useful for placement interpolation. -/
def placed [Finite X] {V : View S X} (hV : V.Separates) (T : Matrix R X K) (f : S → Plane)
    (s : X → ℝ) (hs : (V.map f).Score s) : Gen K R where
  X := X
  view := V.map f
  sep := fun _ _ h => hV (fun a => h (f a) _ rfl)
  s := s
  hs := hs
  T := T

/-- Adjoin an isolated class. -/
def opRel (R : X → X → Prop) : Option X → Option X → Prop
  | none, none => True
  | some x, some y => R x y
  | _, _ => False

/-- Optional active tag. -/
def opt (s : Finset Plane) (V : View Plane X) : View Plane (Option X) where
  rel a x y := a ∈ insert 0 s → opRel (V.rel a) x y
  equivalence a := {
    refl := by
      rintro (_ | x) _
      · trivial
      · exact V.refl a x
    symm := by
      rintro (_ | x) (_ | y) h ha
      all_goals specialize h ha
      all_goals first | exact h | exact V.symm h
    trans := by
      rintro (_ | x) (_ | y) (_ | z) h k ha
      all_goals specialize h ha; specialize k ha
      all_goals first | exact False.elim h | exact False.elim k | trivial | exact V.trans h k }
  fin := (insert 0 s).finite_toSet.subset (by
    rintro _ ⟨_, _, h⟩
    exact (Classical.not_imp.mp h).1)

variable [Field K]

/-- Test in auxiliary context (scores u, legs V; inactive background B;
active input A paired with generator on rows; active-branch score offset c). -/
def test {C : Tariff K} [Finite R] [Finite X]
    (P : Price Site C) (r : ℝ) (s : Finset Plane)
    (V : View Site X) (u : X → ℝ) (A : Matrix X R K) (B : X → K)
    (g : Gen K R) (c : ℝ) : WithBot ℝ :=
  P.score (V.prod ((opt s g.view).map (cloud r)))
    (fun i => u i.1 + i.2.elim 0 (fun x => g.s x + c))
    (fun i => i.2.elim (B i.1) (fun x => ∑ᶠ j, A i.1 j * g.T j x))

/-- Context-monotone generator comparison: replacing h by g shifted back
by the cost c, optionally inside active branch, never increases scored price.
Both generators are confined to the indicated temperatures (zero always implicit)
and an active/inactive tag may be required at these temperatures. -/
structure Gets (C : Tariff K) (r : ℝ) (s : Finset Plane) (c : ℝ) [Finite R]
    (g h : Gen K R) : Prop where
  outIn : g.In s
  inIn : h.In s
  bound (P : Price Site C) {X : Type} [Finite X] {V : View Site X} {u : X → ℝ}
    (hV : V.Separates) (hu : V.Score u) (A B) {t} (ht : s ⊆ t) (a : ℝ) :
    test P r t V u A B g (a - c) ≤ test P r t V u A B h a

end Gen

variable [Field K]

/-- Unit loss multiplier. -/
def tariffUnit (r t : ℝ) (s : Finset Plane) : ℝ :=
  |r| * width (insert 0 s) + (s.card + 2 : ℝ) * t

/-- Unit loss at this tariff (typically multiply by log tag count). -/
def Tariff.unit (C : Tariff K) (r : ℝ) (s : Finset Plane) : ℝ :=
  tariffUnit r C.c s

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {C : Tariff K}

namespace Price

/-- Measurable for σ-algebra generated by unscored prices. -/
def Cyl (f : Price E C → ℝ) : Prop :=
  Measurable[(MeasurableSpace.comap coords inferInstance)] f

/-- Scored quote, in ℝ. -/
def scoreReal [Finite X] (P : Price E C) (V : View E X) (s : X → ℝ) (T : X → K) : ℝ :=
  (P.score V s T).unbotD 0

/-- Hub quote, in ℝ. -/
def hubReal [Finite R] (P : Price Site C) (r : ℝ) (g : Gen K R) (J : ℝ) : ℝ :=
  (P.hubPrice r g J).unbotD 0

end Price

/-- Bounded function. -/
def Bounded {A : Type*} (f : A → ℝ) : Prop := ∃ M, ∀ a, |f a| ≤ M

/-- Integration on prices, extended linearly for convenience. -/
structure Law (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type} [Field K] (C : Tariff K) where
  support : Set (Price E C)
  nonempty : support.Nonempty
  avg : (Price E C → ℝ) →ₗ[ℝ] ℝ
  const (a : ℝ) : avg (fun _ => a) = a
  mono {f g} : Bounded f → Bounded g → (∀ P ∈ support, f P ≤ g P) → avg f ≤ avg g
  dct {f : ℕ → Price E C → ℝ} {g} :
    (∀ n, Price.Cyl (f n)) →
    (∃ M, ∀ n p, |f n p| ≤ M) →
    (∀ P, Tendsto (fun n => f n P) atTop (𝓝 (g P))) →
    Tendsto (fun n => avg (f n)) atTop (𝓝 (avg g))

namespace Law

/-- Point mass. -/
def dirac (P : Price E C) : Law E C where
  support := {P}
  nonempty := Set.singleton_nonempty _
  avg := LinearMap.proj P
  const _ := rfl
  mono _ _ h := h _ rfl
  dct _ _ h := h P

/-- Average scored quote. -/
def score [Finite X] (L : Law E C) (V : View E X) (s : X → ℝ) (T : X → K) : ℝ :=
  L.avg fun P => P.scoreReal V s T

/-- Average hub quote. -/
def hubReal [Finite R] (L : Law Site C) (r : ℝ) (g : Gen K R) (J : ℝ) : ℝ :=
  L.avg fun P => P.hubReal r g J

/-- Average volume (per row). -/
def vol [Finite R] (L : Law Site C) (r : ℝ) (g : Gen K R) : ℝ :=
  L.avg fun P => P.vol r g

/-- Total volume in law. -/
def total [Finite R] (L : Law Site C) (r : ℝ) (g : Gen K R) : ℝ :=
  Nat.card R * L.vol r g

/-- Support consists of exact prices. -/
def Exact (L : Law E (Tariff.cold K)) : Prop :=
  ∀ P ∈ L.support, ∃ H : ExactPrice E K, H.toPrice = P

end Law

/-- Point mass at exact price. -/
def ExactPrice.law (H : ExactPrice E K) : Law E (Tariff.cold K) := .dirac H.toPrice

theorem ExactPrice.exact_law (H : ExactPrice E K) : H.law.Exact := by
  intro P h
  change P = H.toPrice at h
  exact ⟨H, h.symm⟩

/-- Embedding of rows of strip (all row pairs except O × P). -/
def stripIndex {I O H P : Type} : (I × (H ⊕ P)) ⊕ (O × H) → (I ⊕ O) × (H ⊕ P)
  | .inl (i, x) => (.inl i, x)
  | .inr (o, h) => (.inr o, .inl h)

namespace Law

/-- Translation invariance for scores, and strip lower bound on total
volume of restricted product (second factor square and tiled). -/
structure Good (L : Law Site C) : Prop where
  transl {X : Type} [Finite X] {V : View Site X} {s : X → ℝ}
      (hV : V.Separates) (hs : V.Score s) (T : X → K) (e : Site) :
    L.score (V.map (· + e)) s T = L.score V s T
  strip {I O H P : Type} [Finite I] [Finite O] [Finite H] [Finite P]
      {g : Gen K (I ⊕ O)} {h : Gen K (H ⊕ P)} {s : Finset Plane}
      (hg : g.Full) (hh : h.Full) (ig : g.In s) (ih : h.In s)
      (card : Nat.card h.X = Nat.card (H ⊕ P)) {k : ℕ} (tile : h.Tiled k) (r : ℝ) :
    Nat.card (H ⊕ P) * L.total r (g.rows Sum.inl) + Nat.card I * L.total r h +
      Nat.card H * (L.total r g - L.total r (g.rows Sum.inl)) +
      Nat.card O * L.total r (h.rows Sum.inl) -
      (1000 * C.unit r s * Real.log (k + 2)) * Nat.card (I ⊕ O) * Nat.card (H ⊕ P) ≤
    L.total r ((g.prod h).rows stripIndex)

end Law

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.WidthAPI -/
/-!
# API: widths
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open Filter Topology
open scoped Classical

/-- Geometry of Gaussian width. -/
class WidthRules : Prop where
  width_nonneg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (s : Finset E) : 0 ≤ width s
  width_mono {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      {s t : Finset E} (h : s ⊆ t) : width s ≤ width t
  width_singleton {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (x : E) : width {x} = 0
  width_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      [DecidableEq E] (x y : E) : width {x, y} = dist x y
  width_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      [DecidableEq E] (r : ℝ) (s : Finset E) :
    width (s.image (r • ·)) = |r| * width s
  width_isometry {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [DecidableEq F] {f : E → F} (hf : Isometry f)
      (s : Finset E) :
    width (s.image f) = width s
  width_le_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (s : Finset E) : width s ≤ ∑ x ∈ s, ‖x‖

export WidthRules (width_nonneg width_mono width_singleton width_pair
  width_smul width_isometry width_le_sum)

/-- More width rules (including hub asymptotic). -/
class WidthAPI : Prop where
  widthRules : WidthRules
  width_cloud [DecidableEq Site] (r : ℝ) (s : Finset Plane) :
    width (s.image (cloud r)) = |r| * width s
  width_hub [DecidableEq Site] (r : ℝ) {s : Finset Plane} (hs : s.Nonempty) :
    Tendsto (fun J => width (insert (hub J) (s.image (cloud r))) - J)
      atTop (𝓝 (|r| * width s / 2))
  width_triangle {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [DecidableEq E] (x y z : E) :
    width {x, y, z} = (dist x y + dist y z + dist z x) / 2
  width_ball {s : Finset Site} {R : ℝ} (h : 0 ≤ R) (hs : ∀ x ∈ s, ‖x‖ ≤ R) :
    width s ≤ 10 * R
  width_insert_ball [DecidableEq Site] {s : Finset Site} {R : ℝ} (h : 0 ≤ R)
      (hs : ∀ x ∈ s, ‖x‖ ≤ R) (y : Site) :
    width (insert y s) ≤ ‖y‖ + 10 * R

instance [h : WidthAPI] : WidthRules := h.widthRules

export WidthAPI (width_cloud width_hub width_triangle width_ball width_insert_ball)

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Basic.Norm -/
/-!
# Tariff basics

Elementary properties of charges, entry-list norms, operator norm and toll.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open scoped Classical

namespace Tariff

variable {K : Type} [Field K] (C : Tariff K)

lemma full_of_nonarch (h : ¬ C.arch) : C.Full := ⟨fun hn => (h hn).elim⟩

lemma c_nonneg : 0 ≤ C.c := by
  have := C.pos
  unfold c
  split <;> linarith

lemma c_arch (h : C.arch) : C.c = C.lam / 2 := ite_eq_left h

lemma c_nonarch (h : ¬ C.arch) : C.c = 0 := ite_eq_right h

@[simp] lemma cold_c (K : Type) [Field K] : (cold K).c = 0 := (cold K).c_nonarch not_false

@[simp] lemma charge_zero : C.charge 0 = ⊥ := by simp [charge]

@[simp] lemma charge_one : C.charge 1 = 0 := by simp [charge]

lemma charge_of_ne {r : ℝ} (hr : r ≠ 0) : C.charge r = ↑(C.lam * Real.log r) := by
  rw [charge, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_of_ne_zero hr, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]

@[simp] lemma charge_eq_bot {r : ℝ} : C.charge r = ⊥ ↔ r = 0 := by simp [charge]

lemma charge_mul (a b : ℝ) : C.charge (a * b) = C.charge a + C.charge b := by
  rw [charge, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_mul, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add]; rfl

lemma charge_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : C.charge a ≤ C.charge b :=
  ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono C.pos.le (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_mono ha h)

lemma charge_le_charge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C.charge a ≤ C.charge b ↔ a ≤ b := by
  rw [charge, charge, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot C.pos, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_le_logBot ha hb]

@[simp] lemma charge_exp_div (a : ℝ) : C.charge (Real.exp (a / C.lam)) = ↑a := by
  rw [charge, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_exp, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, mul_div_cancel₀ a C.pos.ne']

lemma charge_le_coe {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    C.charge a ≤ ↑r ↔ a ≤ Real.exp (r / C.lam) := by
  rw [← C.charge_exp_div r, C.charge_le_charge ha (Real.exp_pos _).le]

@[simp] lemma scalar_zero : C.scalar 0 = ⊥ := by simp [scalar]

@[simp] lemma scalar_one : C.scalar 1 = 0 := by simp [scalar]

@[simp] lemma scalar_eq_bot {a} : C.scalar a = ⊥ ↔ a = 0 := by simp [scalar]

lemma scalar_of_ne {a} (ha : a ≠ 0) :
    C.scalar a = ↑(C.lam * Real.log (C.abv a)) :=
  C.charge_of_ne (C.abv.pos ha).ne'

lemma scalar_mul (a b) : C.scalar (a * b) = C.scalar a + C.scalar b := by
  rw [scalar, map_mul, C.charge_mul]; rfl

lemma scalar_nonpos {a} : C.scalar a ≤ 0 ↔ C.abv a ≤ 1 := by
  rw [scalar, ← C.charge_one, C.charge_le_charge (C.abv.nonneg a) zero_le_one]

lemma cold_scalar {a : K} (ha : a ≠ 0) : (cold K).scalar a = 0 := by
  rw [scalar]
  have : (cold K).abv a = 1 := ite_eq_right ha
  rw [this, charge_one]

variable {X Y : Type}

lemma magnitude_nonneg {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ C.magnitude f := by
  rw [magnitude]
  split
  · exact Real.sqrt_nonneg _
  · exact Real.iSup_nonneg hf

@[simp] lemma magnitude_zero : C.magnitude (fun _ : X => 0) = 0 := by
  apply le_antisymm _ (C.magnitude_nonneg fun _ => le_rfl)
  rw [magnitude]
  split
  · simp
  · exact Real.iSup_le (fun _ => le_rfl) le_rfl

lemma le_magnitude [Finite X] (f : X → ℝ) (x : X) : f x ≤ C.magnitude f := by
  rw [magnitude]
  split
  · let := Fintype.ofFinite X
    rw [finsum_eq_sum_of_fintype]
    exact Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun i _ => sq_nonneg (f i)) (Finset.mem_univ x))
  · exact Finite.le_ciSup f x

lemma F_nonneg (T : X → K) : 0 ≤ C.F T :=
  C.magnitude_nonneg fun _ => C.abv.nonneg _

lemma Fs_nonneg (s : X → ℝ) (T : X → K) : 0 ≤ C.Fs s T :=
  C.magnitude_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (C.abv.nonneg _)

@[simp] lemma Fs_zero_score (T : X → K) : C.Fs 0 T = C.F T := by
  simp [Fs, F]; rfl

@[simp] lemma Fs_zero (s : X → ℝ) : C.Fs s 0 = 0 := by simp [Fs]

@[simp] lemma F_zero : C.F (0 : X → K) = 0 := by rw [← Fs_zero_score, Fs_zero]

lemma le_F [Finite X] (T : X → K) (x : X) : C.abv (T x) ≤ C.F T :=
  C.le_magnitude (C.abv ∘ T) x

lemma le_Fs [Finite X] (s : X → ℝ) (T : X → K) (x : X) :
    Real.exp (s x / C.lam) * C.abv (T x) ≤ C.Fs s T :=
  C.le_magnitude (fun x => Real.exp (s x / C.lam) * C.abv (T x)) x

lemma Fs_pos [Finite X] (s : X → ℝ) {T : X → K} (h : T ≠ 0) : 0 < C.Fs s T := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (C.abv.pos hx)) (C.le_Fs s T x)

lemma F_pos [Finite X] {T : X → K} (h : T ≠ 0) : 0 < C.F T := by
  rw [← Fs_zero_score]; exact C.Fs_pos 0 h

lemma op_nonneg (A : Matrix Y X K) : 0 ≤ C.op A :=
  Real.iSup_nonneg fun _ => div_nonneg (C.F_nonneg _) (C.F_nonneg _)

lemma op_le {a : ℝ} (ha : 0 ≤ a) (A : Matrix Y X K)
    (h : ∀ x, C.F (mv A x) ≤ a * C.F x) :
    C.op A ≤ a :=
  Real.iSup_le (fun x => div_le_of_le_mul₀ (C.F_nonneg _) ha (h x)) ha

lemma toll_le {a : ℝ} (ha : 0 ≤ a) (A : Matrix Y X K) (s : X → ℝ) (t : Y → ℝ)
    (h : ∀ x, C.Fs t (mv A x) ≤ a * C.Fs s x) :
    C.toll s t A ≤ C.charge a :=
  C.charge_mono (Real.iSup_nonneg fun _ => div_nonneg (C.Fs_nonneg ..) (C.Fs_nonneg ..))
    (Real.iSup_le (fun x => div_le_of_le_mul₀ (C.Fs_nonneg ..) ha (h x)) ha)

@[simp] lemma toll_zero_score (A : Matrix Y X K) :
    C.toll 0 0 A = C.charge (C.op A) := by simp [toll, op]

lemma F_le_of_nonarch (h : ¬ C.arch) {a : ℝ} (ha : 0 ≤ a) {T : X → K}
    (hT : ∀ x, C.abv (T x) ≤ a) : C.F T ≤ a := by
  rw [F, magnitude, ite_eq_right h]; exact Real.iSup_le hT ha

lemma toll_le_of_nonarch [Finite X] (h : ¬ C.arch) (A : Matrix Y X K)
    (s : X → ℝ) (t : Y → ℝ) {c : ℝ}
    (he : ∀ y x, C.scalar (A y x) + ↑(t y) ≤ ↑(c + s x)) :
    C.toll s t A ≤ ↑c := by
  rw [← C.charge_exp_div c]
  apply C.toll_le (Real.exp_pos _).le
  intro v
  rw [Fs, magnitude, ite_eq_right h]
  have hz := mul_nonneg (Real.exp_pos (c / C.lam)).le (C.Fs_nonneg s v)
  refine Real.iSup_le (fun y => ?_) hz
  let := Fintype.ofFinite X
  change Real.exp _ * C.abv (∑ᶠ x, A y x * v x) ≤ _
  rw [finsum_eq_sum_of_fintype]
  induction (Finset.univ : Finset X) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero, mul_zero]
  | insert x u hx ih =>
      rw [Finset.sum_insert hx]
      apply le_trans (mul_le_mul_of_nonneg_left (C.ultra h _ _) (Real.exp_pos _).le)
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
      refine max_le ?_ ih
      rw [map_mul]
      have e := he y x
      rw [add_comm, ← C.charge_exp_div (t y), scalar, ← C.charge_mul,
        C.charge_le_coe (mul_nonneg (Real.exp_pos _).le (C.abv.nonneg _)), add_div, Real.exp_add] at e
      rw [← mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_right e (C.abv.nonneg _))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (C.le_Fs s v x) (Real.exp_pos _).le

end Tariff
lemma tariffUnit_nonneg [WidthAPI] (r : ℝ) {t : ℝ} (ht : 0 ≤ t) (s : Finset Plane) :
    0 ≤ tariffUnit r t s := by
  unfold tariffUnit
  have := width_nonneg (insert 0 s)
  positivity
namespace Tariff
section
variable {K : Type} [Field K] (C : Tariff K) [WidthAPI]

lemma unit_nonneg (r : ℝ) (s : Finset Plane) : 0 ≤ C.unit r s :=
  tariffUnit_nonneg r C.c_nonneg s

lemma unit_mono (r : ℝ) {s t : Finset Plane} (h : s ⊆ t) : C.unit r s ≤ C.unit r t := by
  unfold unit tariffUnit
  gcongr
  · exact width_mono (Finset.insert_subset_insert _ h)
  · exact C.c_nonneg

end

end Tariff

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Norm.Mass -/
/-!
# Logged norms

Logged entry-list norm as soft-max at width `c`. Also some soft-max utilities.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft expBot scaleBot)
open scoped Classical

namespace Tariff

variable {K X : Type} [Field K] (C : Tariff K)

lemma charge_eq {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C.charge a = C.charge b ↔ a = b := by
  rw [le_antisymm_iff, C.charge_le_charge ha hb, C.charge_le_charge hb ha, ← le_antisymm_iff]

/-- Inverse of charge. -/
def uncharge (p : WithBot ℝ) : ℝ :=
  expBot (scaleBot C.lam⁻¹ p)

@[simp] lemma charge_uncharge (p) : C.charge (C.uncharge p) = p := by
  rw [charge, uncharge, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_expBot, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot,
    mul_inv_cancel₀ C.pos.ne', ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one]

lemma uncharge_nonneg (p) : 0 ≤ C.uncharge p :=
  ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _

lemma uncharge_charge {x} (hx : 0 ≤ x) : C.uncharge (C.charge x) = x :=
  (C.charge_eq (C.uncharge_nonneg _) hx).mp (C.charge_uncharge _)

lemma charge_le {x} {p} (hx : 0 ≤ x) : C.charge x ≤ p ↔ x ≤ C.uncharge p := by
  rw [← C.charge_le_charge hx (C.uncharge_nonneg _), C.charge_uncharge]

lemma le_charge {x} {p} (hx : 0 ≤ x) : p ≤ C.charge x ↔ C.uncharge p ≤ x := by
  rw [← C.charge_le_charge (C.uncharge_nonneg _) hx, C.charge_uncharge]

lemma uncharge_strictMono : StrictMono C.uncharge :=
  ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono.comp (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_strictMono (inv_pos.mpr C.pos))

lemma uncharge_add (x y) : C.uncharge (x + y) = C.uncharge x * C.uncharge y := by
  rw [uncharge, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_add]; rfl

@[simp] lemma uncharge_bot : C.uncharge ⊥ = 0 := rfl

@[simp] lemma uncharge_zero : C.uncharge 0 = 1 := by simp [uncharge]

@[simp] lemma uncharge_pos {p} : 0 < C.uncharge p ↔ p ≠ ⊥ := by simp [uncharge]

lemma uncharge_soft [Fintype X] (f : X → WithBot ℝ) :
    C.uncharge (soft C.lam f) = ∑ x, C.uncharge (f x) :=
  ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft C.pos.ne' _

lemma charge_prod (s : Finset X) (f : X → ℝ) :
    C.charge (∏ x ∈ s, f x) = ∑ x ∈ s, C.charge (f x) := by
  rw [charge, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_prod, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_sum]; rfl

lemma scalar_prod (s : Finset X) (f : X → K) :
    C.scalar (∏ x ∈ s, f x) = ∑ x ∈ s, C.scalar (f x) := by
  rw [scalar, map_prod, C.charge_prod]; rfl

lemma charge_pow (x) (n : ℕ) : C.charge (x ^ n) = n • C.charge x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, C.charge_mul, ih, succ_nsmul]

lemma expBot_c (h : C.arch) (x : WithBot ℝ) :
    expBot (scaleBot C.c⁻¹ x) = C.uncharge x ^ 2 := by
  induction x with
  | bot => simp
  | coe x =>
    rw [uncharge, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_coe,
      sq, ← Real.exp_add, C.c_arch h, inv_div]
    congr 1; ring

lemma c_pos (h : C.arch) : 0 < C.c := (C.c_arch h).symm ▸ half_pos C.pos

lemma charge_magnitude [Fintype X] {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    C.charge (C.magnitude f) = soft C.c (fun x => C.charge (f x)) := by
  by_cases h : C.arch
  · have hc := (C.c_pos h).ne'
    apply ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_injective (inv_ne_zero hc)
    apply ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_injective
    rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hc, C.expBot_c h, C.uncharge_charge (C.magnitude_nonneg hf),
      magnitude, ite_eq_left h, finsum_eq_sum_of_fintype, Real.sq_sqrt (by positivity)]
    simp_rw [C.expBot_c h, C.uncharge_charge (hf _)]
  rw [C.c_nonarch h, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
  refine le_antisymm ?_ (Finset.sup_le fun x _ =>
    C.charge_mono (hf _) (C.le_magnitude f x))
  rw [C.charge_le (C.magnitude_nonneg hf), magnitude, ite_eq_right h]
  exact Real.iSup_le (fun x => (C.charge_le (hf x)).mp
    (Finset.le_sup (f := fun x => C.charge (f x)) (Finset.mem_univ x))) (C.uncharge_nonneg _)

/-- Logged entry-list norm (mass). -/
def mass (T : X → K) := C.charge (C.F T)

/-- Scored mass. -/
def marks (s : X → ℝ) (T : X → K) := C.charge (C.Fs s T)

lemma mass_eq [Fintype X] (T : X → K) :
    C.mass T = soft C.c (fun x => C.scalar (T x)) :=
  by rw [mass]; exact C.charge_magnitude fun _ => C.abv.nonneg _

lemma marks_eq [Fintype X] (s) (T : X → K) :
    C.marks s T = soft C.c (fun x => C.scalar (T x) + ↑(s x)) := by
  rw [marks, Fs, C.charge_magnitude fun x =>
    mul_nonneg (Real.exp_pos _).le (C.abv.nonneg _)]
  congr 1; ext
  rw [C.charge_mul, charge_exp_div, add_comm]; rfl

lemma uncharge_mass (T : X → K) : C.uncharge (C.mass T) = C.F T :=
  by rw [mass]; exact C.uncharge_charge (C.F_nonneg _)

lemma uncharge_marks (s) (T : X → K) : C.uncharge (C.marks s T) = C.Fs s T :=
  by rw [marks]; exact C.uncharge_charge (C.Fs_nonneg ..)

lemma uncharge_scalar (a) : C.uncharge (C.scalar a) = C.abv a :=
  C.uncharge_charge (C.abv.nonneg _)

@[simp] lemma marks_zero_score (T : X → K) : C.marks 0 T = C.mass T := by
  simp [marks, mass]

@[simp] lemma marks_zero (s : X → ℝ) : C.marks s 0 = ⊥ := by simp [marks]

@[simp] lemma mass_zero : C.mass (0 : X → K) = ⊥ := by simp [mass]

variable [Finite X]

@[simp] lemma mass_eq_bot {T : X → K} : C.mass T = ⊥ ↔ T = 0 := by
  let := Fintype.ofFinite X
  simp [mass_eq, funext_iff]

@[simp] lemma marks_eq_bot {s} {T : X → K} : C.marks s T = ⊥ ↔ T = 0 := by
  let := Fintype.ofFinite X
  simp [marks_eq, funext_iff]

lemma le_mass (T : X → K) (x) : C.scalar (T x) ≤ C.mass T :=
  by rw [mass]; exact C.charge_mono (C.abv.nonneg _) (C.le_F T x)

lemma le_marks (s) (T : X → K) (x) : C.scalar (T x) + ↑(s x : ℝ) ≤ C.marks s T := by
  let := Fintype.ofFinite X
  rw [C.marks_eq]
  exact ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.le_soft (c := fun x => C.scalar (T x) + ↑(s x)) C.c_nonneg x

end Tariff

section Soft
variable {I J : Type*} [Fintype I] [Fintype J]

lemma soft_congr {w : ℝ} {f g : I → WithBot ℝ} (h : ∀ i, f i = g i) :
    soft w f = soft w g :=
  congrArg _ (funext h)

lemma soft_const_add (w : ℝ) (x : WithBot ℝ) (f : I → WithBot ℝ) :
    soft w (fun i => x + f i) = x + soft w f := by
  rw [add_comm, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  exact soft_congr fun i => add_comm ..

lemma soft_prod (w : ℝ) (f : I × J → WithBot ℝ) :
    soft w f = soft w (fun i => soft w (fun j => f (i, j))) := by
  rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_equiv w (Equiv.sigmaEquivProd I J), ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_sigma]
  rfl

lemma soft_prod' (w : ℝ) (f : I × J → WithBot ℝ) :
    soft w f = soft w (fun j => soft w (fun i => f (i, j))) := by
  rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_equiv w (Equiv.prodComm J I), soft_prod]
  rfl

lemma soft_comm (w : ℝ) (f : I → J → WithBot ℝ) :
    soft w (fun i => soft w (f i)) = soft w (fun j => soft w (fun i => f i j)) :=
  (soft_prod w (Function.uncurry f)).symm.trans (soft_prod' _ _)

lemma soft_single (w : ℝ) (i : I) {f : I → WithBot ℝ} (h : ∀ j, j ≠ i → f j = ⊥) :
    soft w f = f i := by
  by_cases hw : w = 0
  · rw [hw, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup (Finset.mem_univ i))
    by_cases e : j = i
    · rw [e]
    · rw [h j e]; exact bot_le
  apply ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_injective (inv_ne_zero hw)
  apply ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_injective
  rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hw, Fintype.sum_eq_single i]
  exact fun j hj => by rw [h j hj]; rfl

lemma soft_push [DecidableEq J] (w : ℝ) (p : I → J) (f : I → WithBot ℝ) :
    soft w f = soft w (fun j => soft w fun i => if p i = j then f i else ⊥) := by
  symm
  rw [soft_comm]
  refine soft_congr fun i => ?_
  rw [soft_single _ (p i), ite_eq_left rfl]
  exact fun j h => ite_eq_right (Ne.symm h)

lemma soft_inj {w : ℝ} (hw : 0 ≤ w) {f : I → WithBot ℝ} {g : J → WithBot ℝ}
    (r : I → J → Prop) (hr : ∀ i, f i ≠ ⊥ → ∃ j, r i j ∧ f i ≤ g j)
    (hi : ∀ i k j, r i j → r k j → i = k) :
    soft w f ≤ soft w g := by
  let F i j := if r i j then g j else ⊥
  calc
    _ ≤ soft w fun i => soft w (F i) := ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw fun i => by
      by_cases h : f i = ⊥
      · simp [h]
      obtain ⟨j, rj, hj⟩ := hr i h
      exact hj.trans (by simpa only [F, ite_eq_left rj] using ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.le_soft hw (F i) j)
    _ ≤ soft w g := by
      rw [soft_comm]
      refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw fun j => ?_
      by_cases h : ∃ i, r i j
      · obtain ⟨i, h⟩ := h
        rw [soft_single _ i]
        · exact (ite_eq_left h).le
        · exact fun k hk => ite_eq_right fun rk => hk (hi k i j rk h)
      · simp [F, not_exists.mp h]

end Soft

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Norm.Mixed -/
/-!
# Log weights, subadditivity and mixed norms

A useful duality: soft-max at width s ≤ c iff the entries
are bounded by c + s log pᵢ for some subprobability weights p.
Includes s = 0 with conventions.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft expBot scaleBot)
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] {s t : ℝ}

lemma scale_add (s t : ℝ) (x : WithBot ℝ) :
    scaleBot (s + t) x = scaleBot s x + scaleBot t x := by
  induction x <;> simp [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, add_mul]

/-- Log subprobability. -/
def Budget (p : X → WithBot ℝ) : Prop := ∑ x, expBot (p x) ≤ 1

lemma Budget.nonpos {p : X → WithBot ℝ} (h : Budget p) (x) : p x ≤ 0 := by
  rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_le_expBot, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_zero]
  exact le_trans (Finset.single_le_sum (f := fun x => expBot (p x))
    (fun _ _ => ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _) (Finset.mem_univ x)) h

lemma budget_uniform : Budget (fun _ : X => ↑(- Real.log (Fintype.card X))) := by
  rcases isEmpty_or_nonempty X with h | h
  · simp [Budget]
  unfold Budget
  have hc : (0 : ℝ) < Fintype.card X := by positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, Real.exp_neg,
    Real.exp_log hc, mul_inv_cancel₀ hc.ne']

lemma Budget.cost {p : X → WithBot ℝ} (hp : Budget p) (hs : 0 ≤ s) :
    soft s (fun x => scaleBot s (p x)) ≤ 0 := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    exact Finset.sup_le fun x _ =>
      (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono le_rfl (hp.nonpos x)).trans (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_zero _).le
  rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot (inv_pos.mpr hs), ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_zero,
    ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_le_expBot, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hs.ne', ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_zero]
  simpa only [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, inv_mul_cancel₀ hs.ne', ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one]

lemma soft_budget (hs : 0 ≤ s) (f : X → WithBot ℝ) :
    ∃ p, Budget p ∧ ∀ x, f x ≤ soft s f + scaleBot s (p x) := by
  rcases hs.eq_or_lt with rfl | hs
  · refine ⟨_, budget_uniform, fun x => ?_⟩
    rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, zero_mul, WithBot.coe_zero, add_zero]
    exact ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.le_soft le_rfl _ _
  cases h : soft s f with
  | bot =>
    exact ⟨_, budget_uniform, fun x => by rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_eq_bot.mp h x]; exact bot_le⟩
  | coe a =>
    refine ⟨fun x => scaleBot s⁻¹ (f x + ↑(-a)), ?_, fun x => ?_⟩
    · unfold Budget
      rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hs.ne', ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const, h, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_zero, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_zero]
    · rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_inv_cancel₀ hs.ne', ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one, add_comm, add_assoc, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]

lemma Budget.bound {p f : X → WithBot ℝ} (hp : Budget p) (hs : 0 ≤ s) {c}
    (h : ∀ x, f x ≤ c + scaleBot s (p x)) :
    soft s f ≤ c := by
  refine (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono hs h).trans ?_
  rw [soft_const_add]
  exact add_le_of_nonpos_right (hp.cost hs)

lemma scale_antitone {x : WithBot ℝ} (hx : x ≤ 0) (h : s ≤ t) :
    scaleBot t x ≤ scaleBot s x := by
  induction x with
  | bot => exact le_rfl
  | coe x => exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonpos_right h (WithBot.coe_le_coe.mp hx))

lemma soft_mono_width (hs : 0 ≤ s) (h : s ≤ t) (f : X → WithBot ℝ) :
    soft s f ≤ soft t f := by
  obtain ⟨p, hp, hf⟩ := soft_budget (hs.trans h) f
  exact hp.bound hs fun x =>
    (hf x).trans (by gcongr; exact scale_antitone (hp.nonpos x) h)

lemma expBot_combo (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) (x y : WithBot ℝ) :
    expBot (scaleBot s x + scaleBot t y) ≤ s * expBot x + t * expBot y := by
  have hn := add_nonneg (mul_nonneg hs (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg x)) (mul_nonneg ht (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg y))
  cases x with
  | bot => rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_bot, WithBot.bot_add]; exact hn
  | coe x =>
    cases y with
    | bot => rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_bot, WithBot.add_bot]; exact hn
    | coe y => exact convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) hs ht h

lemma Budget.combo {p q : X → WithBot ℝ} (hp : Budget p) (hq : Budget q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) :
    Budget (fun x => scaleBot s (p x) + scaleBot t (q x)) := by
  unfold Budget
  refine (Finset.sum_le_sum fun x _ => expBot_combo hs ht h (p x) (q x)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact (add_le_add (mul_le_of_le_one_right hs hp) (mul_le_of_le_one_right ht hq)).trans h.le

lemma soft_subadditive (hs : 0 ≤ s) (ht : 0 ≤ t) (f g : X → WithBot ℝ) :
    soft (s + t) (fun x => f x + g x) ≤ soft s f + soft t g := by
  have h := add_nonneg hs ht
  rcases h.eq_or_lt with hz | hpos
  · rw [← hz, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    exact Finset.sup_le fun x _ => add_le_add (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.le_soft hs _ _) (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.le_soft ht _ _)
  obtain ⟨p, hp, hf⟩ := soft_budget hs f
  obtain ⟨q, hq, hg⟩ := soft_budget ht g
  apply (hp.combo hq (div_nonneg hs h) (div_nonneg ht h)
    (by rw [← add_div, div_self hpos.ne'])).bound h
  intro x
  rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot,
    mul_div_cancel₀ s hpos.ne', mul_div_cancel₀ t hpos.ne', add_add_add_comm]
  exact add_le_add (hf x) (hg x)

lemma soft_mix (hs : 0 ≤ s) (hle : s ≤ t) (f : X → Y → WithBot ℝ) :
    soft s (fun x => soft t (f x)) ≤ soft t (fun y => soft s (fun x => f x y)) := by
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le hle
  let c := soft (s + u) (fun y => soft s (fun x => f x y))
  obtain ⟨p, hp, hf⟩ := soft_budget (hs.trans hle) (fun y => soft s (fun x => f x y))
  choose q hq hg using fun y => soft_budget hs (fun x => f x y)
  let a x y := c + scaleBot s (p y) + scaleBot s (q y x)
  calc
    _ ≤ soft s (fun x => soft s (a x)) := by
      refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono hs fun x => ?_
      have h (y) : f x y ≤ a x y + scaleBot u (p y) := by
        dsimp only [a]
        rw [add_right_comm, add_assoc c, ← scale_add]
        exact (hg y x).trans (add_le_add (hf y) le_rfl)
      exact (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono (hs.trans hle) h).trans ((soft_subadditive hs hu _ _).trans
        (add_le_of_nonpos_right (hp.cost hu)))
    _ ≤ c := by
      rw [soft_comm]
      exact hp.bound hs fun y => (hq y).bound hs fun _ => le_rfl

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Norm.Scalar -/
/-!
# Scalar sums

Scalar and vector triangle inequality in logs; matrix-vector API and Cauchy-Schwarz.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft)
open scoped Classical

namespace Tariff

variable {K X : Type} [Field K] (C : Tariff K)

lemma uncharge_soft_arch [Fintype X] (h : C.arch) (f : X → WithBot ℝ) :
    C.uncharge (soft C.c f) = Real.sqrt (∑ x, (C.uncharge (f x)) ^ 2) := by
  calc
    _ = Real.sqrt (C.uncharge (soft C.c f) ^ 2) :=
      (Real.sqrt_sq (C.uncharge_nonneg _)).symm
    _ = _ := by rw [← C.expBot_c h, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft (C.c_pos h).ne']; simp_rw [C.expBot_c h]

lemma scalar_sum [Fintype X] (f : X → K) :
    C.scalar (∑ x, f x) ≤ soft (C.c + C.c) (fun x => C.scalar (f x)) := by
  by_cases h : C.arch
  · rw [C.c_arch h, add_halves, ← C.uncharge_strictMono.le_iff_le, C.uncharge_scalar,
      C.uncharge_soft]
    simpa only [C.uncharge_scalar] using C.abv.sum_le Finset.univ f
  generalize ha : soft _ (fun x => C.scalar (f x)) = a
  have h0 (x) : C.scalar (f x) ≤ a := ha ▸
    ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.le_soft (add_nonneg C.c_nonneg C.c_nonneg) (fun x => C.scalar (f x)) x
  rw [scalar, C.charge_le (C.abv.nonneg _)]
  induction (Finset.univ : Finset X) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero]; exact C.uncharge_nonneg _
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (C.ultra h _ _).trans
      (max_le ((C.charge_le (C.abv.nonneg _)).mp (h0 x)) ih)

variable {I : Type} [Fintype I] [Finite X]

lemma mass_sum (f : I → X → K) :
    C.mass (∑ i, f i) ≤ soft (C.c + C.c) (fun i => C.mass (f i)) := by
  let := Fintype.ofFinite X
  simp_rw [C.mass_eq, Finset.sum_apply]
  exact (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun x => C.scalar_sum (fun i => f i x)).trans
    (soft_mix C.c_nonneg (le_add_of_nonneg_right C.c_nonneg) _)

end Tariff

section mv
variable {K X Y Z : Type} [Field K]

lemma mv_apply [Fintype X] (A : Matrix Y X K) (T : X → K) (y) :
    mv A T y = ∑ x, A y x * T x :=
  finsum_eq_sum_of_fintype _

lemma mv_eq_mulVec [Fintype X] (A : Matrix Y X K) (T : X → K) :
    mv A T = A.mulVec T :=
  funext (mv_apply A T)

@[simp] lemma mv_zero (A : Matrix Y X K) : mv A 0 = 0 := by ext; simp [mv]

@[simp] lemma zero_mv (T : X → K) : mv (0 : Matrix Y X K) T = 0 := by ext; simp [mv]

@[simp] lemma one_mv [Finite X] [DecidableEq X] (T : X → K) : mv 1 T = T := by
  let := Fintype.ofFinite X
  rw [mv_eq_mulVec, Matrix.one_mulVec]

lemma mul_mv [Finite X] [Fintype Y] (B : Matrix Z Y K) (A : Matrix Y X K) (T) :
    mv (B * A) T = mv B (mv A T) := by
  let := Fintype.ofFinite X
  simp_rw [mv_eq_mulVec, Matrix.mulVec_mulVec]

@[simp] lemma mv_single [Finite X] [DecidableEq X] (A : Matrix Y X K) (x) (a) (y) :
    mv A (Pi.single x a) y = A y x * a := by
  let := Fintype.ofFinite X
  simp [mv_apply, Pi.single_apply]

/-- Matrix application as a linear map. -/
def mvLinear [Finite X] (A : Matrix Y X K) : (X → K) →ₗ[K] (Y → K) where
  toFun := mv A
  map_add' := by
    let := Fintype.ofFinite X
    simp [mv_eq_mulVec, Matrix.mulVec_add]
  map_smul' := by
    let := Fintype.ofFinite X
    simp [mv_eq_mulVec, Matrix.mulVec_smul]

lemma mv_add [Finite X] (A : Matrix Y X K) (T U) : mv A (T + U) = mv A T + mv A U :=
  (mvLinear A).map_add ..

lemma mv_sum [Finite X] (A : Matrix Y X K) (s : Finset Z) (f : Z → X → K) :
    mv A (∑ i ∈ s, f i) = ∑ i ∈ s, mv A (f i) :=
  map_sum (mvLinear A) ..

lemma mv_smul [Finite X] (A : Matrix Y X K) (a : K) (T) : mv A (a • T) = a • mv A T :=
  (mvLinear A).map_smul ..

end mv

namespace Tariff

variable {K X Y : Type} [Field K] (C : Tariff K) [Finite X]

lemma mass_single [DecidableEq X] (x : X) (a : K) : C.mass (Pi.single x a) = C.scalar a := by
  let := Fintype.ofFinite X
  rw [mass_eq, soft_single _ x, Pi.single_eq_same]
  intro y hy; simp [hy]

lemma marks_single [DecidableEq X] (s) (x : X) (a : K) :
    C.marks s (Pi.single x a) = C.scalar a + ↑(s x) := by
  let := Fintype.ofFinite X
  rw [marks_eq, soft_single _ x, Pi.single_eq_same]
  intro y hy; simp [hy]

lemma mass_smul (a : K) (T : X → K) :
    C.mass (a • T) = C.scalar a + C.mass T := by
  let := Fintype.ofFinite X
  simp_rw [mass_eq, Pi.smul_apply, smul_eq_mul, scalar_mul, soft_const_add]

lemma mass_tmul [Finite Y] (T : X → K) (U : Y → K) :
    C.mass (tmul T U) = C.mass T + C.mass U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [mass_eq, mass_eq, mass_eq, soft_prod]
  simp_rw [tmul, scalar_mul, soft_const_add, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]

lemma mass_equiv [Finite Y] (e : X ≃ Y) (T : Y → K) : C.mass (T ∘ e) = C.mass T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [mass_eq, mass_eq]; exact ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_equiv _ e (fun x => C.scalar (T x))

lemma dot_bound [Fintype Y] (A T : Y → K) (s : Y → ℝ) :
    C.scalar (∑ y, A y * T y) ≤ C.marks s T + C.marks (-s) A := by
  rw [marks_eq, marks_eq]
  refine (C.scalar_sum _).trans (le_trans ?_ (soft_subadditive C.c_nonneg C.c_nonneg _ _))
  apply le_of_eq; refine soft_congr fun y => ?_
  rw [add_add_add_comm, Pi.neg_apply, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero, C.scalar_mul, add_comm]

lemma mv_bound [Finite Y] (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (T : X → K) :
    C.marks t (mv A T) ≤ C.marks s T +
      C.marks (fun i : Y × X => t i.1 - s i.2) (fun i => A i.1 i.2) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [marks_eq, marks_eq (X := Y × X), soft_prod, ← soft_const_add]
  refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun y => ?_
  rw [mv_apply]
  refine (add_le_add (C.dot_bound _ _ s) le_rfl).trans ?_
  rw [add_assoc, C.marks_eq (-s), ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  apply add_le_add le_rfl
  apply le_of_eq; refine soft_congr fun x => ?_
  rw [add_assoc, ← WithBot.coe_add, add_comm ((-s) _), sub_eq_add_neg]
  rfl

end Tariff

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Norm.Op -/
/-!
# Operator norms

Operator costs as optimal bounds on change in mass (or marks); some estimates.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft)
open scoped Classical

namespace Tariff

variable {K X Y : Type} [Field K] (C : Tariff K) [Finite X] [Finite Y]

omit [Finite Y] in
lemma ratio_le (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (T) (c) :
    C.Fs t (mv A T) / C.Fs s T ≤ C.uncharge c ↔
    C.marks t (mv A T) ≤ C.marks s T + c := by
  rw [← C.uncharge_strictMono.le_iff_le (a := C.marks ..), C.uncharge_marks,
    C.uncharge_add, C.uncharge_marks, mul_comm]
  by_cases h : T = 0
  · simp [h, C.uncharge_nonneg]
  exact div_le_iff₀ (C.Fs_pos _ h)

lemma toll_le_iff (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (c) :
    C.toll s t A ≤ c ↔ ∀ T, C.marks t (mv A T) ≤ C.marks s T + c := by
  rw [toll, C.charge_le (Real.iSup_nonneg fun _ =>
    div_nonneg (C.Fs_nonneg ..) (C.Fs_nonneg ..)), ciSup_le_iff]
  · exact forall_congr' fun T => C.ratio_le ..
  · refine ⟨_, Set.forall_mem_range.mpr fun T =>
      (C.ratio_le ..).mpr (C.mv_bound s t A T)⟩

lemma marks_mv (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (T) :
    C.marks t (mv A T) ≤ C.marks s T + C.toll s t A :=
  (C.toll_le_iff ..).mp le_rfl T

omit [Finite X] [Finite Y] in
/-- The unweighted toll. -/
def feeOp (A : Matrix Y X K) : WithBot ℝ :=
  C.charge (C.op A)

omit [Finite X] [Finite Y] in
lemma feeOp_eq (A : Matrix Y X K) : C.feeOp A = C.toll 0 0 A :=
  by rw [feeOp]; exact (C.toll_zero_score A).symm

lemma feeOp_le (A : Matrix Y X K) (c) :
    C.feeOp A ≤ c ↔ ∀ T, C.mass (mv A T) ≤ C.mass T + c := by
  simp only [feeOp_eq, toll_le_iff, marks_zero_score]

lemma mass_mv (A : Matrix Y X K) (T) :
    C.mass (mv A T) ≤ C.mass T + C.feeOp A :=
  (C.feeOp_le ..).mp le_rfl T

lemma entry_toll (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (y) (x) :
    C.scalar (A y x) + ↑(t y) ≤ ↑(s x) + C.toll s t A := by
  have h := (C.le_marks _ _ y).trans (C.marks_mv s t A (Pi.single x 1))
  simpa [marks_single] using h

lemma le_feeOp (A : Matrix Y X K) (y) (x) : C.scalar (A y x) ≤ C.feeOp A := by
  simpa [feeOp] using C.entry_toll 0 0 A y x

lemma toll_bound (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) :
    C.toll s t A ≤ C.marks (fun i : Y × X => t i.1 - s i.2) (fun i => A i.1 i.2) :=
  (C.toll_le_iff ..).mpr (C.mv_bound s t A)

lemma feeOp_bound (A : Matrix Y X K) :
    C.feeOp A ≤ C.mass (fun i : Y × X => A i.1 i.2) := by
  have h := C.toll_bound 0 0 A
  simp only [Pi.zero_apply] at h
  rw [show (fun i : Y × X => (0 : ℝ) - 0) = 0 by ext; simp, marks_zero_score] at h
  rw [feeOp_eq]; exact h

@[simp] lemma toll_eq_bot {s : X → ℝ} {t : Y → ℝ} {A : Matrix Y X K} :
    C.toll s t A = ⊥ ↔ A = 0 := by
  constructor
  · intro h
    ext y x
    simpa [h] using C.entry_toll s t A y x
  · rintro rfl
    exact bot_unique ((C.toll_le_iff ..).mpr (by simp))

@[simp] lemma feeOp_eq_bot {A : Matrix Y X K} : C.feeOp A = ⊥ ↔ A = 0 := by
  rw [feeOp_eq, toll_eq_bot]

lemma feeOp_ultra (h : ¬ C.arch) {A : Matrix Y X K} {c}
    (he : ∀ y x, C.scalar (A y x) ≤ c) : C.feeOp A ≤ c := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  apply (C.feeOp_bound A).trans
  rw [mass_eq, C.c_nonarch h, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
  exact Finset.sup_le fun _ _ => he _ _

lemma cold_scalar_nonpos (a : K) : (cold K).scalar a ≤ 0 := by
  by_cases h : a = 0
  · simp [h]
  · exact (cold_scalar h).le

lemma cold_feeOp_nonpos (A : Matrix Y X K) : (cold K).feeOp A ≤ 0 :=
  (cold K).feeOp_ultra not_false fun _ _ => cold_scalar_nonpos _

lemma cold_feeOp {A : Matrix Y X K} (h : A ≠ 0) : (cold K).feeOp A = 0 := by
  apply le_antisymm (cold_feeOp_nonpos A)
  contrapose! h
  ext y x
  by_contra ne
  exact h.not_ge ((cold_scalar ne).symm.le.trans ((cold K).le_feeOp A y x))

lemma feeOp_one [DecidableEq X] : C.feeOp (1 : Matrix X X K) ≤ 0 :=
  (C.feeOp_le ..).mpr (by simp)

lemma feeOp_mul {I : Type} [Fintype I] (B : Matrix Y I K) (A : Matrix I X K) :
    C.feeOp (B * A) ≤ C.feeOp A + C.feeOp B := by
  refine (C.feeOp_le ..).mpr fun T => ?_
  rw [mul_mv, ← add_assoc]
  exact (C.mass_mv B _).trans (add_le_add (C.mass_mv A _) le_rfl)

/-- One nonzero per column ⇒ operator cost bounded by maximum row mass. -/
lemma feeOp_rows {A : Matrix Y X K} (h : ∀ i j x, A i x ≠ 0 → A j x ≠ 0 → i = j)
    {c} (he : ∀ y, C.mass (A y) ≤ c) :
    C.feeOp A ≤ c := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  refine (C.feeOp_le ..).mpr fun T => ?_
  let U y x := if A y x = 0 then 0 else T x
  calc
    C.mass _ ≤ soft C.c (fun y => C.mass (U y) + c) := by
      rw [mass_eq]
      refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun y => ?_
      have e : mv A T y = ∑ x, A y x * U y x := by
        rw [mv_apply]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hy : A y x = 0 <;> simp [U, hy]
      rw [e]
      refine (C.dot_bound _ _ 0).trans ?_
      rw [neg_zero, marks_zero_score, marks_zero_score]
      exact add_le_add le_rfl (he y)
    _ ≤ C.mass T + c := by
      rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
      apply add_le_add _ le_rfl
      simp_rw [C.mass_eq]
      rw [← soft_prod _ (fun i : Y × X => C.scalar (U i.1 i.2))]
      apply soft_inj C.c_nonneg (fun i x => i.2 = x ∧ A i.1 x ≠ 0)
      · rintro ⟨y, x⟩
        by_cases hy : A y x = 0
        · simp [U, hy]
        · exact fun _ => ⟨x, ⟨rfl, hy⟩, by simp [U, hy]⟩
      · rintro ⟨i, x⟩ ⟨j, y⟩ z ⟨rfl, hi⟩ ⟨rfl, hj⟩
        exact Prod.ext (h _ _ _ hi hj) rfl

lemma mass_sparse {T : X → K} (h : ∀ x y, T x ≠ 0 → T y ≠ 0 → x = y)
    {c} (he : ∀ x, C.scalar (T x) ≤ c) : C.mass T ≤ c := by
  by_cases h0 : T = 0
  · simp [h0]
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h0
  rw [mass_eq, soft_single _ x]
  · exact he x
  · exact fun y hy => C.scalar_eq_bot.mpr (by_contra fun ne => hy (h y x ne hx))

lemma feeOp_sparse {A : Matrix Y X K}
    (hr : ∀ y i j, A y i ≠ 0 → A y j ≠ 0 → i = j)
    (hc : ∀ i j x, A i x ≠ 0 → A j x ≠ 0 → i = j)
    {c} (he : ∀ y x, C.scalar (A y x) ≤ c) :
    C.feeOp A ≤ c :=
  C.feeOp_rows hc fun y => C.mass_sparse (hr y) (he y)

end Tariff

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Norm.Kron -/
/-!
# Matrix tensor products

Operator cost (even with scores) for tensor products, via slices in
each direction for the upper bound. Also the auxiliary norming functional.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft)
open scoped Classical Kronecker

variable {K X Y X' Y' : Type} [Field K] [Finite X] [Finite X']

lemma mv_kron (A : Matrix Y X K) (B : Matrix Y' X' K) (T) (i) :
    mv (A ⊗ₖ B) T i =
      mv A (fun x => mv B (fun x' => T (x, x')) i.2) i.1 := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  simp_rw [mv_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    mul_assoc, ← Finset.mul_sum]

lemma mv_kron_tmul (A : Matrix Y X K) (B : Matrix Y' X' K) (T) (T') :
    mv (A ⊗ₖ B) (tmul T T') = tmul (mv A T) (mv B T') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  ext i
  rw [mv_kron]
  simp_rw [tmul, mv_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma mv_kron_one [DecidableEq X'] (A : Matrix Y X K) (T : X × X' → K) :
    mv (A ⊗ₖ (1 : Matrix X' X' K)) T = (fun i => mv A (fun x => T (x, i.2)) i.1) := by
  ext
  simp [mv_kron]

/-- Sum of scores, on product. -/
def pairScore {X Y : Type} (s : X → ℝ) (t : Y → ℝ) : X × Y → ℝ :=
  fun i => s i.1 + t i.2

lemma pairScore_zero (X Y : Type) :
    pairScore (0 : X → ℝ) (0 : Y → ℝ) = 0 := by ext; simp [pairScore]

namespace Tariff

variable (C : Tariff K) [Finite Y] [Finite Y']

lemma marks_first {I : Type} [Fintype I] (s : I → ℝ) (t : X → ℝ) (T : I × X → K) :
    C.marks (pairScore s t) T = soft C.c (fun i => C.marks t (fun x => T (i, x)) + ↑(s i)) := by
  let := Fintype.ofFinite X
  rw [marks_eq, soft_prod]
  refine soft_congr fun i => ?_
  rw [marks_eq, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  exact soft_congr fun _ => by rw [add_assoc, pairScore, WithBot.coe_add]; ac_rfl

lemma marks_second {I : Type} [Fintype I] (s : X → ℝ) (t : I → ℝ) (T : X × I → K) :
    C.marks (pairScore s t) T = soft C.c (fun i => C.marks s (fun x => T (x, i)) + ↑(t i)) := by
  let := Fintype.ofFinite X
  rw [marks_eq, soft_prod']
  refine soft_congr fun i => ?_
  rw [marks_eq, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  exact soft_congr fun _ => by rw [add_assoc, pairScore, WithBot.coe_add]

lemma marks_tmul (s : X → ℝ) (t : Y → ℝ) (T U) :
    C.marks (pairScore s t) (tmul T U) = C.marks s T + C.marks t U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp_rw [marks_eq]
  rw [soft_prod, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine soft_congr fun i => ?_
  rw [← soft_const_add]
  refine soft_congr fun j => ?_
  simp [pairScore, scalar_mul]; ac_rfl

lemma toll_add_le {s : X → ℝ} {t : Y → ℝ} {A : Matrix Y X K} {a b}
    (h : ∀ T, C.marks t (mv A T) + a ≤ C.marks s T + b) :
    C.toll s t A + a ≤ b := by
  cases a with
  | bot => simp
  | coe a =>
    have g : C.toll s t A ≤ b + ↑(-a) := by
      refine (C.toll_le_iff ..).mpr fun T => ?_
      rw [← add_assoc]
      refine le_trans ?_ (add_le_add (h T) le_rfl)
      rw [add_assoc, ← WithBot.coe_add]; simp
    refine (add_le_add g le_rfl).trans ?_
    rw [add_assoc, ← WithBot.coe_add]; simp

lemma toll_kron (s : X → ℝ) (t : Y → ℝ) (s' : X' → ℝ) (t' : Y' → ℝ)
    (A : Matrix Y X K) (B : Matrix Y' X' K) :
    C.toll (pairScore s s') (pairScore t t') (A ⊗ₖ B) = C.toll s t A + C.toll s' t' B := by
  apply le_antisymm
  · let := Fintype.ofFinite X
    let := Fintype.ofFinite Y'
    refine (C.toll_le_iff ..).mpr fun T => ?_
    let U (i : X × Y') := mv B (fun x' => T (i.1, x')) i.2
    calc
      _ ≤ C.marks (pairScore s t') U + C.toll s t A := by
        rw [marks_second, marks_second, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
        refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun i => ?_
        rw [add_right_comm]
        simp_rw [mv_kron]
        exact add_le_add (C.marks_mv s t A _) le_rfl
      _ ≤ _ := by
        rw [add_comm (C.toll s t A), ← add_assoc]
        apply add_le_add _ le_rfl
        rw [marks_first, marks_first, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
        refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun i => ?_
        rw [add_right_comm]
        exact add_le_add (C.marks_mv s' t' B (fun x => T (i, x))) le_rfl
  · refine C.toll_add_le fun T => ?_
    rw [add_comm]
    refine C.toll_add_le fun U => ?_
    rw [add_comm, add_left_comm, ← add_assoc,
      ← C.marks_tmul, ← C.marks_tmul, ← mv_kron_tmul]
    exact C.marks_mv ..

lemma feeOp_kron (A : Matrix Y X K) (B : Matrix Y' X' K) :
    C.feeOp (A ⊗ₖ B) ≤ C.feeOp A + C.feeOp B := by
  simpa only [feeOp_eq, pairScore_zero] using (C.toll_kron 0 0 0 0 A B).le

lemma feeOp_kron_one [DecidableEq X'] (A : Matrix Y X K) :
    C.feeOp (A ⊗ₖ (1 : Matrix X' X' K)) ≤ C.feeOp A :=
  (C.feeOp_kron ..).trans (add_le_of_nonpos_right (C.feeOp_one))

lemma exists_norming [C.Full] {T : X → K} (hT : T ≠ 0) :
    ∃ A : X → K, A ≠ 0 ∧ C.mass A + C.mass T = C.scalar (∑ᶠ x, A x * T x) := by
  let := Fintype.ofFinite X
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hT
  simp_rw [finsum_eq_sum_of_fintype]
  by_cases h : C.arch
  case neg =>
    obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun x => C.scalar (T x))
      ⟨x₀, Finset.mem_univ _⟩
    have eq : C.scalar (T x) = C.mass T := by
      refine le_antisymm (C.le_mass ..) ?_
      rw [mass_eq, C.c_nonarch h, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
      exact Finset.sup_le hx
    refine ⟨Pi.single x 1, fun e => ?_, ?_⟩
    · simpa using congrFun e x
    · simp [mass_single, Pi.single_apply, eq]
  obtain ⟨e, he⟩ := Full.full h
  let A x := e.symm ((starRingEnd ℂ) (e (T x)))
  have hab (x) : C.abv (A x) = C.abv (T x) := by simp [← he, A]
  refine ⟨A, fun h0 => (C.abv.pos hx₀).ne' ?_, ?_⟩
  · rw [← hab, h0, Pi.zero_apply, map_zero]
  have hF : C.F A = C.F T := congrArg C.magnitude (funext hab)
  apply C.uncharge_strictMono.injective
  rw [C.uncharge_add, C.uncharge_mass, C.uncharge_mass, hF,
    C.uncharge_scalar, ← he, map_sum]
  have he' (x) : e (A x * T x) = (C.abv (T x) ^ 2 : ℝ) := by
    rw [map_mul, show e (A x) = _ from e.apply_symm_apply _,
      Complex.conj_mul', he, Complex.ofReal_pow]
  simp_rw [he', ← Complex.ofReal_sum]
  rw [F, magnitude, ite_eq_left h, finsum_eq_sum_of_fintype,
    Real.mul_self_sqrt (by positivity), Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rfl

end Tariff

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
