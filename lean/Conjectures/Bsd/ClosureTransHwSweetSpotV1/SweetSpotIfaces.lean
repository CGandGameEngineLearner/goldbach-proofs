import Mathlib
import Conjectures.Bsd.ClosureDotPort02.HwGeoFlatDefs
import Conjectures.Bsd.ClosureExportHwCoreMega.M10TTensorPrices

/-!
Pure signature-only sweet-spot interface pack for the shared Transcendence +
HeckeWeil foundations feeding BOTH `OAI.NumberTheory.ShaFiniteness.Initial.Produce`
and `OAI.NumberTheory.BSD.WeakBSD` / `EllipticRank.Main` (`L-bsd-rank-upper-rational`).

Reuses verbatim already-merged modules on `origin/main`:
- `Conjectures.Bsd.ClosureDotPort02.HwGeoFlatDefs`
  (`OAI.NumberTheory.Transcendence.Tensor.{Plane, Layout, tpi, tpow, tmul, bits, Flat.width}`)
- `Conjectures.Bsd.ClosureExportHwCoreMega.M10TTensorPrices`
  (`Conjectures.Bsd.HwCoreMega.T.{Tariff, Layout, mv, soft, tmul, ExactPrice, Place, Coeff}`)

Zero overlap with:
- `ClosureShaAvInitialBaseV1` (`p269`: `PNT.Effective`, `ERH`, `PrismAPI`, `WAPI`, `Flats.API`, `Star.Goal`)
- `ClosureUpperSweetSpotV1` (`p271`: `BudgetShort`, `BudgetsDeliverLong`, `BalletV4`, `PasBoardPackV2`,
  `FoldCoverV2`, `ExplicitPsiV2`, `FlatsBarrierV3`, `FlatsStampV3`)
- `ClosureOaiPort01..08`, `ClosureHwTWidthScoreVol`, `ClosureHwPrismForgeWire`, `LfunctionRational`

Source attribution: `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
Zero theorems, zero lemmas, zero instances, zero proof bodies, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.TransHwSweetSpotV1

open Filter Topology
open scoped Classical

/-! ## Track T1: Schanuel.ExteriorCost.Sphere (689 L, pure Mathlib) -/

/-- Sweet-spot target 1 (`OAI/NumberTheory/Transcendence/Schanuel/ExteriorCost/Sphere.lean`):
on a finite-dimensional real inner product space `E`, triangular support functions
`max (max 0 ⟪x, v⟫) ⟪x, w⟫` span a uniformly dense subspace of `C(Metric.sphere (0 : E) 1, ℝ)`. -/
def ExteriorSphereDenseProp : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    Dense (Submodule.span ℝ
      {f : C(Metric.sphere (0 : E) 1, ℝ) | ∃ v w : E, ∀ x : Metric.sphere (0 : E) 1,
        f x = max (max 0 (inner ℝ (x : E) v)) (inner ℝ (x : E) w)}
      : Set C(Metric.sphere (0 : E) 1, ℝ))

/-! ## Track T2 & T3: Shared.SpectralBooks (Fermion + Energy + Kernel) -/

namespace Fermion

abbrev State := Finset ℕ

/-- Twice the fermionic energy; each occupied mode `i` costs `2 * i + 1`. -/
def weight (S : State) : ℕ := ∑ i ∈ S, (2 * i + 1)

/-- Finite set of all fermionic states with doubled energy at most `B`. -/
def states (B : ℤ) : Finset State :=
  ((Finset.range B.toNat).powerset).filter (fun S => (weight S : ℤ) ≤ B)

/-- Nonempty fermionic state labels with doubled energy at most `H`. -/
abbrev Label (H : ℕ) := ↥((states (H : ℤ)).erase ∅)

/-- Forward power-series expansion of `(1 - X)^(-k)`, extended by zero on negative degrees. -/
def forwardKernel (k : ℕ) : ℤ → ℤ
  | .ofNat n => PowerSeries.coeff n (PowerSeries.invOneSubPow ℤ k).val
  | .negSucc _ => 0

/-- Expansion at infinity of `(1 - X)^(-k)`. -/
def reverseKernel (k : ℕ) (s : ℤ) : ℤ :=
  (-1 : ℤ) ^ k * forwardKernel k (-s - (k : ℤ))

/-- Backward difference operator corresponding to multiplication by `1 - X`. -/
def kernelDifference (f : ℤ → ℤ) (s : ℤ) : ℤ := f s - f (s - 1)

end Fermion

/-- Sweet-spot target 2 (`OAI/NumberTheory/Transcendence/Shared/SpectralBooks/{Fermion,Energy}.lean`):
existence of cutoff sequences `H, E : ℕ → ℕ` and shift `s : ℕ → ℤ` realizing prescribed
asymptotic label/state rates `t, u` and shifted intermediate rates `√(t^2 + u^2 ± δ)`. -/
def SpectralEnergyScaledDimsProp : Prop :=
  ∀ (t u δ : ℝ), 0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    ∃ (H E : ℕ → ℕ) (s : ℕ → ℤ),
      (∀ᶠ n in atTop,
        0 < Fintype.card (Fermion.Label (H n)) ∧ 0 < (Fermion.states (E n : ℤ)).card) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (Fintype.card (Fermion.Label (H n))) / (n : ℝ))
        atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ => Real.logb 2 ((Fermion.states (E n : ℤ)).card) / (n : ℝ))
        atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ =>
        Real.logb 2 (((H n + 1) ^ 3 *
          (Fermion.states ((E n : ℤ) + (H n : ℤ) + 2 * s n)).card : ℕ)) / (n : ℝ))
        atTop (𝓝 (Real.sqrt (t ^ 2 + u ^ 2 + δ))) ∧
      Tendsto (fun n : ℕ =>
        Real.logb 2 (((H n + 1) ^ 3 *
          (Fermion.states ((E n : ℤ) + (H n : ℤ) - 2 * s n)).card : ℕ)) / (n : ℝ))
        atTop (𝓝 (Real.sqrt (t ^ 2 + u ^ 2 - δ)))

/-- Sweet-spot target 3 (`OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Kernel.lean`):
exact binomial evaluation, backward-difference recurrence, zero-order equality, and
pole-clearing cancellation between the forward and reversed Wick kernels. -/
def SpectralKernelCancelProp : Prop :=
  (∀ (k n : ℕ), Fermion.forwardKernel (k + 1) (n : ℤ) = ((k + n).choose k : ℤ)) ∧
  (∀ (k : ℕ),
    Fermion.kernelDifference (Fermion.forwardKernel (k + 1)) = Fermion.forwardKernel k) ∧
  (∀ (k : ℕ),
    Fermion.kernelDifference (Fermion.reverseKernel (k + 1)) = Fermion.reverseKernel k) ∧
  (Fermion.forwardKernel 0 = Fermion.reverseKernel 0) ∧
  (∀ (L k : ℕ), k ≤ L →
    Fermion.kernelDifference^[L] (Fermion.forwardKernel k) =
      Fermion.kernelDifference^[L] (Fermion.reverseKernel k))

/-! ## Track T4: PeriodRelations.Score (reuses `ClosureDotPort02.HwGeoFlatDefs`) -/

namespace Score

abbrev Plane := OAI.NumberTheory.Transcendence.Tensor.Plane
abbrev Layout := OAI.NumberTheory.Transcendence.Tensor.Layout

/-- Verbatim `Tensor.Flat.Profile` (exponential units, base 2). -/
structure Profile where
  ρ : ∀ {X : Type}, Layout Plane X → (X → ℂ) → ℝ
  nonneg : ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → ℂ),
    0 ≤ ρ L T
  zero : ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X),
    ρ L 0 = 0
  mono : ∀ {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ},
    L.Res T M U → ρ M U ≤ ρ L T
  prod : ∀ {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (T : ∀ i, X i → ℂ),
    ρ (OAI.NumberTheory.Transcendence.Tensor.Layout.pi L) (OAI.NumberTheory.Transcendence.Tensor.tpi T) = ∏ i, ρ (L i) (T i)
  weak : ∀ (s : Finset Plane), ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ (s : Set Plane) →
    ∀ {I : Type} [Fintype I] [Nonempty I] (T : I → X → ℂ), ∃ i : I,
      ρ L (∑ j : I, T j) ≤
        ρ L (T i) * (2 : ℝ) ^ (c * OAI.NumberTheory.Transcendence.Tensor.bits I)

def Profile.log (v : Profile) {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ :=
  Real.logb 2 (v.ρ L T)

def IsScore {S X : Type} (L : Layout S X) (s : X → ℝ) : Prop :=
  L.Pure (fun x => Multiplicative.ofAdd (s x))

abbrev total {X : Type} (s : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ :=
  fun x => ∑ i : Fin n, s (x i)

def Hit (v : Profile) {X : Type} (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) (r : ℝ) : Prop :=
  ∃ (M : X → ℂ) (c : ℝ), L.Pure M ∧
    (∀ x : X, M x ≠ 0 → c ≤ s x) ∧ r = v.ρ L (T * M) * Real.exp c

def Bid (v : Profile) {X : Type} (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ n : ℕ, 0 < n ∧
    Hit v (L.pow n) (OAI.NumberTheory.Transcendence.Tensor.tpow T n) (total s n) (r ^ n)

def rate (v : Profile) {X : Type} (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  sSup {r : ℝ | Bid v L T s r}

def fee (v : Profile) {X : Type} (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  Real.log (rate v L T s)

def Conic (v : Profile) : Prop :=
  ∀ {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (T : X → ℂ)
    (p q : S → Plane) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      v.log (L.map (fun i => a • p i + b • q i)) T ≤
        a * v.log (L.map p) T + b * v.log (L.map q) T

end Score

/-- Sweet-spot target 4 (`OAI/NumberTheory/Transcendence/PeriodRelations/Score/{Basic,Sectors}.lean`):
joint convexity, positive homogeneity, and translation invariance of scored cold fees
and plain profile logs under any conic `Profile`. -/
def PeriodScoreConicProp : Prop :=
  ∀ (v : Score.Profile), Score.Conic v →
    (∀ {S X : Type} [Finite X] [Nonempty X] (L : Score.Layout S X)
      {s t : X → ℝ}, Score.IsScore L s → Score.IsScore L t →
      ∀ (T : X → ℂ) (p q : S → Score.Plane) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
        Score.fee v (L.map (fun i => a • p i + b • q i)) T (fun x => a * s x + b * t x) ≤
          a * Score.fee v (L.map p) T s + b * Score.fee v (L.map q) T t) ∧
    (∀ {S X : Type} [Finite X] [Nonempty X] (L : Score.Layout S X)
      {s : X → ℝ}, Score.IsScore L s →
      ∀ (T : X → ℂ) (p : S → Score.Plane) {a : ℝ}, 0 ≤ a →
        Score.fee v (L.map (fun i => a • p i)) T (fun x => a * s x) =
          a * Score.fee v (L.map p) T s) ∧
    (∀ {S X : Type} [Finite X] [Nonempty X] (L : Score.Layout S X)
      {s : X → ℝ}, Score.IsScore L s →
      ∀ (T : X → ℂ) (p : S → Score.Plane) (z : Score.Plane),
        Score.fee v (L.map (fun i => p i + z)) T s = Score.fee v (L.map p) T s) ∧
    (∀ {S X : Type} [Finite X] [Nonempty X] (L : Score.Layout S X)
      (T : X → ℂ) (p : S → Score.Plane) {a : ℝ}, 0 ≤ a →
        v.log (L.map (fun i => a • p i)) T = a * v.log (L.map p) T) ∧
    (∀ {S X : Type} [Finite X] [Nonempty X] (L : Score.Layout S X)
      (T : X → ℂ) (p : S → Score.Plane) (z : Score.Plane),
        v.log (L.map (fun i => p i + z)) T = v.log (L.map p) T)

/-! ## Track T5: PeriodRelations.TensorCost.GaussianWidth (reuses `HwGeoFlatDefs`) -/

namespace GaussWidth

abbrev Plane := OAI.NumberTheory.Transcendence.Tensor.Plane
abbrev width := OAI.NumberTheory.Transcendence.Tensor.Flat.width

def det (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

def Side (K : Set Plane) (a b : Plane) : Prop :=
  a ≠ b ∧ a ∈ K ∧ b ∈ K ∧ ∀ x ∈ K,
    0 ≤ det (b - a) (x - a) ∧ (det (b - a) (x - a) = 0 → x ∈ segment ℝ a b)

def halfPerimeter (K : Set Plane) : ℝ :=
  (∑ᶠ e : {e : Plane × Plane // Side K e.1 e.2}, dist e.val.1 e.val.2) / 2

def delta (S : Finset Plane) : ℝ :=
  halfPerimeter (convexHull ℝ (S : Set Plane))

def plus : Plane := WithLp.toLp 2 ![1 / 2, 0]
def minus : Plane := WithLp.toLp 2 ![-1 / 2, 0]
def uPt (η : ℝ) : Plane := WithLp.toLp 2 ![0, η]
def vPt (η : ℝ) : Plane := WithLp.toLp 2 ![-1 / 2, 4 * η]
def wPt (η : ℝ) : Plane := WithLp.toLp 2 ![1 / 2, 4 * η]

open scoped Pointwise in
def cloud (η : ℝ) : Finset Plane :=
  let a := uPt η - plus
  let b := uPt η - minus
  ({uPt η, plus, minus} : Finset Plane) + ({0, -(a + a), -(a + b)} : Finset Plane)

end GaussWidth

open scoped Pointwise in
/-- Sweet-spot target 5 (`OAI/NumberTheory/Transcendence/PeriodRelations/TensorCost/{Basic,GaussianWidth}.lean`):
planar half-perimeter equals Gaussian mean width `Δ S = width S`, Minkowski additivity,
translation invariance, and uniform cloud width bound `≤ 20`. -/
def PeriodGaussWidthFormulaProp : Prop :=
  (∀ (S : Finset GaussWidth.Plane), GaussWidth.delta S = GaussWidth.width S) ∧
  (∀ (S T : Finset GaussWidth.Plane), S.Nonempty → T.Nonempty →
    GaussWidth.width (S + T) = GaussWidth.width S + GaussWidth.width T) ∧
  (∀ (S : Finset GaussWidth.Plane) (p : GaussWidth.Plane),
    GaussWidth.width ({p} + S) = GaussWidth.width S) ∧
  (∀ (η : ℝ), 0 < η → η ≤ 1 → GaussWidth.width (GaussWidth.cloud η) ≤ 20)

/-! ## Track H6: HeckeWeil.Flats.Sort.Batch (735 L, pure Mathlib) -/

namespace SortBatch

/-- Sequential scan accumulating state from `init`. -/
def runAux {α : Type} {n : ℕ} (init : α) (step : Fin n → α → α) : (k : ℕ) → k ≤ n → α
  | 0, _ => init
  | k + 1, h => step ⟨k, h⟩ (runAux init step k (Nat.le_of_lt h))

def run {α : Type} (n : ℕ) (init : α) (step : Fin n → α → α) : Fin (n + 1) → α :=
  fun i => runAux init step i.val (Nat.le_of_lt_succ i.isLt)

/-- Forward-fill holes using the most recent available entry. -/
def fill {α : Type} {n : ℕ} (x : Fin n → Option α) : Fin n → Option α :=
  let scan := run n none (fun i p => if (x i).isSome then x i else p)
  fun i => scan i.succ

/-- Reorder data by stable sorting of keys. -/
def reorder {α β : Type} {n : ℕ} [LinearOrder α] (keys : Fin n → α) (data : Fin n → β) :
    Fin n → β :=
  data ∘ Tuple.sort keys

/-- Original index at each sorted position. -/
def sortIdx {α : Type} {n : ℕ} [LinearOrder α] (keys : Fin n → α) : Fin n → Fin n :=
  Tuple.sort keys

/-- Deliver at index `i` from a priority-earlier equal key via sort + forward-fill. -/
def deliver {α β : Type} {n : ℕ} [LinearOrder α]
    (keys : Fin n → α) (data : Fin n → Option β) : Fin n → Option β :=
  let filled := fill (reorder keys data)
  reorder (sortIdx keys) filled

end SortBatch

/-- Sweet-spot target 6 (`OAI/NumberTheory/HeckeWeil/Flats/Sort/{Reorder,Batch}.lean`):
correctness of forward-fill, stable-sort delivery, batched memory lookup, and padded initial-block
sorting permutation (`seq_sorted`). Distinct from `ClosureOaiPort02` (which only ported `Sort.Pass`). -/
def HwFlatsSortBatchProp : Prop :=
  (∀ {α : Type} {n : ℕ} {x : Fin n → Option α} {a : α} {j i : Fin n},
    j ≤ i → x j = some a →
    (∀ k : Fin n, j ≤ k → k ≤ i → (x k).isSome → x k = some a) →
    SortBatch.fill x i = some a) ∧
  (∀ {α β : Type} {n : ℕ} [LinearOrder α] {keys : Fin n → α} {x : Fin n → Option β}
    {a : β} {i j : Fin n},
    j ≤ i → keys j = keys i → x j = some a →
    (∀ k : Fin n, keys k = keys i → (x k).isSome → x k = some a) →
    SortBatch.deliver keys x i = some a) ∧
  (∀ {α β ι : Type} {m n : ℕ} [LinearOrder α] (mem : Fin m → ι),
    Function.Surjective mem →
    ∀ (key : ι → α), Function.Injective key →
    ∀ (data : ι → β) (query : Fin n → ι) (i : Fin n),
      SortBatch.deliver (Fin.append (fun j => key (mem j)) (fun j => key (query j)))
        (Fin.append (fun j => some (data (mem j))) (fun _ => none))
        (i.natAdd m) = some (data (query i))) ∧
  (∀ {R γ : Type} {n m : ℕ} [LinearOrder γ] (lt : n ≤ m)
    (x : Fin m → R) (σ : Equiv.Perm (Fin m)) (key : R → γ),
    Monotone (key ∘ x ∘ σ) →
    (∀ i j : Fin m, i.val < n → n ≤ j.val → key (x i) < key (x j)) →
    ∃ τ : Equiv.Perm (Fin n), ∀ i : Fin n, σ (Fin.castLE lt i) = Fin.castLE lt (τ i))

/-! ## Track H7: HeckeWeil.Flats.Euc (Translation + Gain, pure binary group energy) -/

namespace EucGain

/-- Quadruple inequality for a squared distance (verbatim `Flats.Euc.Square`). -/
structure Square {S : Type} (d : S → S → ℝ) : Prop where
  self : ∀ x : S, d x x = 0
  comm : ∀ x y : S, d x y = d y x
  quad : ∀ a b c e : S, d a b + d c e ≤ d a c + d b c + d b e + d a e

/-- Translation energy at increment `a` over a finite additive group. -/
def shift {G : Type} [AddCommGroup G] [Fintype G] (d : G → G → ℝ) (a : G) : ℝ :=
  Finset.expect Finset.univ (fun x : G => d x (x + a))

/-- Mean absolute deviation. -/
def scatter {S : Type} [Fintype S] (f : S → ℝ) : ℝ :=
  Finset.expect Finset.univ (fun x : S =>
    |f x - Finset.expect Finset.univ f|)

/-- Finite metric price satisfying the quadruple inequality (blocks zero-distance exploits). -/
structure QuadMetric (S : Type) where
  d : S → S → ℝ
  nonneg : ∀ x y : S, 0 ≤ d x y
  sq : Square (fun x y => d x y ^ 2)

/-- Small scatter in squared distance for every translation increment. -/
def Concentrated {G : Type} [AddCommGroup G] [Fintype G] (p : QuadMetric G) (e : ℝ) : Prop :=
  ∀ a : G, scatter (fun x : G => p.d x (x + a) ^ 2) ≤ e

end EucGain

/-- Sweet-spot target 7 (`OAI/NumberTheory/HeckeWeil/Flats/Euc/{Translation,Gain}.lean`):
parallelogram subadditivity on binary groups, grid energy bound, subset-sum cube sampling
with explicit scatter error, and near-saturation stability (`near_max`). -/
def HwFlatsEucSampleCubeProp : Prop :=
  (∀ {G : Type} [AddCommGroup G] [Fintype G] {d : G → G → ℝ},
    EucGain.Square d → (∀ a : G, a + a = 0) → ∀ a b : G,
      EucGain.shift d (a + b) ≤ EucGain.shift d a + EucGain.shift d b) ∧
  (∀ {G ι : Type} [AddCommGroup G] [Fintype G] {d : G → G → ℝ},
    EucGain.Square d → (∀ a : G, a + a = 0) → ∀ (f : ι → G) (s : Finset ι),
      EucGain.shift d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, EucGain.shift d (f i)) ∧
  (∀ {G : Type} [AddCommGroup G] [Fintype G] {k : ℕ} (p : EucGain.QuadMetric G),
    (∀ x : G, x + x = 0) → ∀ {e : ℝ}, EucGain.Concentrated p e → ∀ (a : Fin k → G),
      ∃ q : EucGain.QuadMetric (Finset (Fin k)), ∀ s t : Finset (Fin k),
        |q.d s t ^ 2 - EucGain.shift (fun x y => p.d x y ^ 2) (∑ i ∈ symmDiff s t, a i)| ≤
          (Fintype.card (Finset (Fin k) × Finset (Fin k)) : ℝ) * e) ∧
  (∀ {G : Type} [AddCommGroup G] [Fintype G] {k : ℕ} (p : EucGain.QuadMetric G),
    (∀ x : G, x + x = 0) → ∀ (a : Fin k → G) {w δ : ℝ}, 0 ≤ δ →
      (∀ i : Fin k, EucGain.shift (fun x y => p.d x y ^ 2) (a i) ≤ w) →
      (k : ℝ) * w - δ ≤ EucGain.shift (fun x y => p.d x y ^ 2) (∑ i : Fin k, a i) →
      ∀ s : Finset (Fin k),
        |EucGain.shift (fun x y => p.d x y ^ 2) (∑ i ∈ s, a i) - (s.card : ℝ) * w| ≤ δ)

/-! ## Track H8: HeckeWeil.T.Norm (reuses `ClosureExportHwCoreMega.M10TTensorPrices`) -/

namespace HwNorm

abbrev Tariff := Conjectures.Bsd.HwCoreMega.T.Tariff
abbrev mv {X Y R : Type} [AddCommMonoid R] [Mul R] :=
  @Conjectures.Bsd.HwCoreMega.T.mv X Y R _ _
abbrev soft {I : Type} [Fintype I] :=
  @Conjectures.Bsd.HwCoreMega.T.soft I _

def pairScore {X Y : Type} (s : X → ℝ) (t : Y → ℝ) : X × Y → ℝ :=
  fun i => s i.1 + t i.2

def Fs {K X : Type} [Field K] (C : Tariff K) (s : X → ℝ) (T : X → K) : ℝ :=
  C.magnitude (fun x => Real.exp (s x / C.lam) * C.abv (T x))

def marks {K X : Type} [Field K] (C : Tariff K) (s : X → ℝ) (T : X → K) : WithBot ℝ :=
  C.charge (Fs C s T)

def mass {K X : Type} [Field K] (C : Tariff K) (T : X → K) : WithBot ℝ :=
  C.charge (C.F T)

def toll {K X Y : Type} [Field K] (C : Tariff K) (s : X → ℝ) (t : Y → ℝ)
    (A : Matrix Y X K) : WithBot ℝ :=
  C.charge (⨆ x : X → K, Fs C t (mv A x) / Fs C s x)

def feeOp {K X Y : Type} [Field K] (C : Tariff K) (A : Matrix Y X K) : WithBot ℝ :=
  C.charge (C.op A)

def Full {K : Type} [Field K] (C : Tariff K) : Prop :=
  C.arch → ∃ e : K ≃+* ℂ, ∀ a : K, ‖e a‖ = C.abv a

end HwNorm

/-- Sweet-spot target 8 (`OAI/NumberTheory/HeckeWeil/T/Norm/{Scalar,Op,Kron}.lean`):
additivity of scored operator toll under Kronecker product, subadditivity of unweighted
operator fee, softmax triangle inequality for scalars, and existence of dual norming tensors. -/
def HwTNormKronProp : Prop :=
  (∀ {K X Y X' Y' : Type} [Field K] [Finite X] [Finite Y] [Finite X'] [Finite Y']
    (C : HwNorm.Tariff K) (s : X → ℝ) (t : Y → ℝ) (s' : X' → ℝ) (t' : Y' → ℝ)
    (A : Matrix Y X K) (B : Matrix Y' X' K),
      HwNorm.toll C (HwNorm.pairScore s s') (HwNorm.pairScore t t')
        (Matrix.kroneckerMap (· * ·) A B) =
        HwNorm.toll C s t A + HwNorm.toll C s' t' B) ∧
  (∀ {K X Y X' Y' : Type} [Field K] [Finite X] [Finite Y] [Finite X'] [Finite Y']
    (C : HwNorm.Tariff K) (A : Matrix Y X K) (B : Matrix Y' X' K),
      HwNorm.feeOp C (Matrix.kroneckerMap (· * ·) A B) ≤
        HwNorm.feeOp C A + HwNorm.feeOp C B) ∧
  (∀ {K X : Type} [Field K] [Fintype X] (C : HwNorm.Tariff K) (f : X → K),
      C.scalar (∑ x : X, f x) ≤ HwNorm.soft (C.c + C.c) (fun x : X => C.scalar (f x))) ∧
  (∀ {K X : Type} [Field K] [Finite X] (C : HwNorm.Tariff K), HwNorm.Full C →
      ∀ {T : X → K}, T ≠ 0 →
        ∃ A : X → K, A ≠ 0 ∧
          HwNorm.mass C A + HwNorm.mass C T = C.scalar (∑ᶠ x : X, A x * T x))

/-! ## Track H9: HeckeWeil.T.Extract.Hull (reuses `M10TTensorPrices`) -/

namespace HwExtract

abbrev Layout := Conjectures.Bsd.HwCoreMega.T.Layout
abbrev ExactPrice := Conjectures.Bsd.HwCoreMega.T.ExactPrice
abbrev Place (K : Type) [Field K] [NumberField K] := Conjectures.Bsd.HwCoreMega.T.Place K
abbrev Coeff {K : Type} [Field K] [NumberField K] (v : Place K) :=
  Conjectures.Bsd.HwCoreMega.T.Coeff v
abbrev tmul {X Y K : Type} [Mul K] := @Conjectures.Bsd.HwCoreMega.T.tmul X Y K _
abbrev soft {I : Type} [Fintype I] := @Conjectures.Bsd.HwCoreMega.T.soft I _

/-- An atom: local scalar times embedded global tensor. -/
def piece {K : Type} [Field K] [NumberField K] {v : Place K} (k : Coeff v)
    {X : Type} (T : X → K) (a : k.F) : X → k.F :=
  letI := k.field
  fun x => a * k.emb (T x)

/-- Asking price of an atom: exact global price plus local thermal mass. -/
def bid {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] {v : Place K} {t : ℝ}
    (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)
    {X : Type} [Finite X] (L : Layout E X) (T : X → K) (a : k.F) : WithBot ℝ :=
  letI := k.field
  H.val L T + HwNorm.mass (k.tariff ht) (piece k T a)

/-- Softmax-assembled offers for the envelope pricing book. -/
def offers {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] {v : Place K} {t : ℝ}
    (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t) (w : ℝ)
    {X : Type} [Finite X] (L : Layout E X) (T : X → k.F) : Set (WithBot ℝ) :=
  letI := k.field
  {b : WithBot ℝ | ∃ (I : Type) (_ : Fintype I) (U : I → X → K) (a : I → k.F),
    (∑ i : I, piece k (U i) (a i)) = T ∧
    soft w (fun i : I => bid H k ht L (U i) (a i)) = b}

/-- Soft envelope price book (verbatim `HeckeWeil.T.Pan.book`). -/
def bookVal {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] {v : Place K} {t : ℝ}
    (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t) (w : ℝ)
    {X : Type} [Finite X] (L : Layout E X) (T : X → k.F) : WithBot ℝ :=
  sInf (offers H k ht w L T)

end HwExtract

/-- Sweet-spot target 9 (`OAI/NumberTheory/HeckeWeil/T/Extract/Hull.lean`):
softmax closure, atom bid upper bound, tensor-product submultiplicativity, and thermal mass
lower bound for the soft envelope book `Pan.book`. -/
def HwTExtractEnvelopeProp : Prop :=
  ∀ {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] {v : HwExtract.Place K} {t : ℝ}
    (H : HwExtract.ExactPrice E K) (k : HwExtract.Coeff v) (ht : 0 < t) (w : ℝ),
    letI := k.field
    (∀ {X : Type} [Finite X] (L : HwExtract.Layout E X) (T : X → K) (a : k.F),
      HwExtract.bookVal H k ht w L (HwExtract.piece k T a) ≤
        HwExtract.bid H k ht L T a) ∧
    (0 ≤ w → ∀ {X I : Type} [Finite X] [Fintype I]
      (L : HwExtract.Layout E X) (T : I → X → k.F),
      HwExtract.bookVal H k ht w L (∑ i : I, T i) ≤
        HwExtract.soft w (fun i : I => HwExtract.bookVal H k ht w L (T i))) ∧
    (0 ≤ w → ∀ {X Y : Type} [Finite X] [Finite Y] [DecidableEq E]
      (L : HwExtract.Layout E X) (M : HwExtract.Layout E Y) (T : X → k.F) (U : Y → k.F),
      HwExtract.bookVal H k ht w (L.prod M) (HwExtract.tmul T U) ≤
        HwExtract.bookVal H k ht w L T + HwExtract.bookVal H k ht w M U) ∧
    ((k.tariff ht).c + (k.tariff ht).c ≤ w →
      ∀ {X : Type} [Finite X] (L : HwExtract.Layout E X) (T : X → k.F),
        HwNorm.mass (k.tariff ht) T ≤ HwExtract.bookVal H k ht w L T)

/-! ## Glue Statement Uniting All 9 Shared Transcendence + HeckeWeil Pillars -/

/-- Master glue proposition combining all 9 disjoint sweet-spot targets shared by
`OAI.NumberTheory.ShaFiniteness.Initial.Produce` and `OAI.NumberTheory.BSD.WeakBSD`. -/
def GlueTransHwSharedFoundations : Prop :=
  ExteriorSphereDenseProp ∧
  SpectralEnergyScaledDimsProp ∧
  SpectralKernelCancelProp ∧
  PeriodScoreConicProp ∧
  PeriodGaussWidthFormulaProp ∧
  HwFlatsSortBatchProp ∧
  HwFlatsEucSampleCubeProp ∧
  HwTNormKronProp ∧
  HwTExtractEnvelopeProp

end Conjectures.Bsd.TransHwSweetSpotV1
