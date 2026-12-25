import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Expect
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice
import Conjectures.Bsd.ClosurePatchUpperFaithfulV3.EViewPaidV3

/-!
Pure signature-only sweet-spot interface pack for the remaining unported
`OAI/NumberTheory/HeckeWeil/Flats` + `T` + `TensorRate` + `Money` stack needed
to close `L-bsd-upper-ss-flats-barrier-v3` unconditionally (carrier prime 443).

Reuses verbatim already-merged modules on `origin/main` (`d83937dca`):
- `Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice`
  (`ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.{Price, Laws}`)
- `Conjectures.Bsd.ClosurePatchUpperFaithfulV3.EViewPaidV3`
  (`Conjectures.Bsd.PatchUpperFaithfulV3.V3.{TipV3, railViewV3, returnRailV3, NearV3, PaidV3}`)

Zero `:= True` stubs, zero shadow definitions of `Price`/`Laws`/`EViewV3`/`PaidV3`/
`NearV3`/`FlatsScaleV2`/`TripV3`, zero custom tactics (`oom`/`Wire`/`Money`),
zero theorems, zero lemmas, and zero global instances.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/Flats/{Spec,Induction,Barrier}.lean
- OAI/NumberTheory/HeckeWeil/Flats/Euc/{Frame,Mesh,Orientation,MeshProof}.lean
- OAI/NumberTheory/HeckeWeil/T/Exact/Laws.lean
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsV1

open scoped BigOperators
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open Conjectures.Bsd.PatchUpperFaithfulV3.V3

/-! ## 1. Verbatim `TensorPrice.Laws` (19/19 `assemblyStep` already merged in P269) -/

/-- Exact `TensorPrice.Laws` type from `ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice`.
Upstream `OAI/NumberTheory/HeckeWeil/T/Exact/Laws.lean` (`hwAssembled`). -/
def TensorPriceLawsProp : Prop :=
  ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws

/-! ## 2. Faithful Euclidean Flatness (OAI `Euc.Flat`, using `Price ℚ`, NOT `TensorPrice`) -/

/-- Euclidean sites in dimension `k` (verbatim `OAI.Flats.Euc.Space`). -/
abbrev EucSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Signed coordinate directions (verbatim `OAI.Flats.Euc.Axis`). -/
abbrev EucAxis (k : ℕ) := Bool × Fin k

/-- Faithful Euclidean flatness using transcendence `Price ℚ`
(verbatim `OAI.NumberTheory.HeckeWeil.Flats.Euc.Flat`). -/
def EucFlatOAI (k : ℕ) : Prop :=
  ∃ p : Price ℚ (EucSpace k), p.d = dist

/-- Base cases `k = 0, 1, 2` from `TensorPrice.Laws.plane ℚ` + `Price.pull`
(verbatim base of `OAI/NumberTheory/HeckeWeil/Flats/Induction.lean`). -/
def EucFlatBase012Prop : Prop :=
  Laws → EucFlatOAI 0 ∧ EucFlatOAI 1 ∧ EucFlatOAI 2

/-- Induction assembly from base case `Laws.plane ℚ` and inductive step
(verbatim `OAI/NumberTheory/HeckeWeil/Flats/Induction.lean`). -/
def EucInductionAssemblyProp : Prop :=
  Laws →
  (∀ k : ℕ, 2 ≤ k → EucFlatOAI k → EucFlatOAI (k + 1)) →
  ∀ k : ℕ, EucFlatOAI k

/-! ## 3. Faithful Euclidean Orientation Frame (`OAI.Flats.Euc.Frame` / `FrameAPI`) -/

/-- Finite palette in Euclidean space with pairwise rational distance caps.
Verbatim port of `OAI.NumberTheory.HeckeWeil.Flats.Euc.Frame`. -/
structure EucFrame (k : ℕ) where
  M : ℕ
  L : ℕ
  h : ℕ
  m : ℕ
  M_pos : 0 < M
  L_pos : 0 < L
  h_pos : 0 < h
  m_pos : 0 < m
  le : L ≤ M
  Site : Type
  [finite : Finite Site]
  center : Site
  diode : EucAxis k → Site
  plus : Fin k → Site
  minus : Fin k → Site
  mark : Site → EucSpace k
  mark_center : mark center = 0
  mark_plus (i : Fin k) : mark (plus i) = EuclideanSpace.single i (M : ℝ)
  mark_minus (i : Fin k) : mark (minus i) = EuclideanSpace.single i (-(M : ℝ))
  cap : Site → Site → ℚ
  cap_pos (a b : Site) : 0 < cap a b
  cap_mark (a b : Site) : dist (mark a) (mark b) ≤ (cap a b : ℝ)
  cap_cost (i : Fin k) : cap (plus i) (minus i) = 2 * M
  splice : ℚ
  splice_pos : 0 < splice

namespace EucFrame

variable {k : ℕ} (f : EucFrame k)

abbrev Row (S : Type) := f.Site → S

variable {S : Type} (p : Price ℚ S)

def Fits (r : f.Row S) : Prop :=
  ∀ a b, p.d (r a) (r b) ≤ f.cap a b

def Joins (r s : f.Row S) (cost : ℝ) : Prop :=
  ∀ a, p.d (r a) (s a) ≤ cost

structure Pair (r s : f.Row S) : Prop where
  source : f.Fits p r
  target : f.Fits p s
  link : f.Joins p r s 1

structure Chain (r s : Fin f.m → f.Row S) : Prop where
  pair (i : Fin f.m) : f.Pair p (r i) (s i)
  step (i j : Fin f.m) : i.val + 1 = j.val → f.Joins p (s i) (r j) f.splice
  closing (i j : Fin f.m) :
    i.val = 0 → j.val + 1 = f.m → f.Joins p (r i) (s j) 1

def catalyst (r : f.Row S) : ℝ :=
  ∑ i, p.d (r (f.plus i)) (r (f.minus i))

def credit : ℝ := k * (2 * (f.M : ℝ))

def probe (r s : f.Row S) (a : EucAxis k) : ℝ :=
  p.d (r f.center) (s (f.diode a))

structure Valid (η : ℝ) : Prop where
  edge {S : Type} (p : Price ℚ S) (r s : f.Row S) :
    f.Pair p r s →
    ∃ a : EucAxis k,
      p.d (r f.center) (s f.center) + f.h * (f.catalyst p r + f.catalyst p s) ≤
        f.h * (2 * f.credit) - k * (f.L : ℝ) + k * f.probe p r s a + η
  chain {S : Type} (p : Price ℚ S) (r s : Fin f.m → f.Row S) :
    f.Chain p r s → ∀ a : EucAxis k,
      (k : ℝ) / f.m * (∑ i, f.probe p (r i) (s i) a)
      + f.h * ∑ i, (f.catalyst p (r i) + f.catalyst p (s i)) ≤
        f.h * (f.m * (2 * f.credit)) + k * (f.L : ℝ) + η

end EucFrame

/-- Verbatim `OAI.NumberTheory.HeckeWeil.Flats.Euc.FrameAPI`. -/
def EucFrameAPI : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ¬ EucFlatOAI (k + 1) →
    ∀ η : ℝ, 0 < η → ∃ f : EucFrame k, f.Valid η

/-- Upstream `OAI/NumberTheory/HeckeWeil/Flats/Euc/Orientation.lean`. -/
def EucFrameAPIProp : Prop :=
  Laws → EucFrameAPI

/-! ## 4. Faithful Euclidean Mesh (`OAI.Flats.Euc.Mesh` / `MeshAPI`) -/

/-- Ports numbered below `N`; at most `d` reversible routes.
Verbatim port of `OAI.NumberTheory.HeckeWeil.Flats.Euc.Mesh`. -/
structure EucMesh (N d : ℕ) where
  step : Fin d → Fin N → Fin N
  back (i : Fin d) : Function.Involutive (step i)
  walk (x : Fin N) {P : Fin N → Prop} :
    P x → (∀ i y, P y → P (step i y)) → ∀ y, P y
  center (p : Price ℚ (Fin N)) :
    (∀ i x, p.d x (step i x) ≤ 1) →
    ∃ y, (𝔼 x, p.d y x) ≤ 3

/-- Verbatim `OAI.NumberTheory.HeckeWeil.Flats.Euc.MeshAPI`. -/
def EucMeshAPI : Prop :=
  ∀ (k : ℕ), 0 < k → ¬ EucFlatOAI k →
    ∀ (r : ℕ), 0 < r → ∀ start : ℕ,
      ∃ e ≥ start, ∃ d : ℕ, d ^ r ≤ 2 ^ e ∧ Nonempty (EucMesh (2 ^ e) d)

/-- Upstream `OAI/NumberTheory/HeckeWeil/Flats/Euc/MeshProof.lean`. -/
def EucMeshAPIProp : Prop :=
  Laws → EucMeshAPI

/-! ## 5. Closing Barrier over Faithful `EucFlatOAI` and `PatchUpperFaithfulV3.V3` -/

/-- Parameterized single-scale closing barrier matching verbatim
`OAI/NumberTheory/HeckeWeil/Flats/Barrier.lean` (`save`, `acc`, `no_trip`) and
`OAI/NumberTheory/HeckeWeil/Flats/Barrier/Obstruction.lean`, directly reusing
`PatchUpperFaithfulV3.V3.{TipV3, railViewV3, returnRailV3, NearV3, PaidV3}`
with zero custom `oom` tactics and zero shadow definitions. -/
def NoTripOfEucFlatOAIProp : Prop :=
  ∀ (k n E d m s z : ℕ),
    1 ≤ k → 0 < E → n ≤ E → E ≤ n + d →
    E * (2 * k * d + 3 * (4 * k + 2)) + (m + k * n) ≤ E * s →
    E * (3 * (4 * k + 2)) + k * n ≤ z →
    EucFlatOAI k →
    ¬ (∃ (A : Type) (_ : Finite A), Nat.card A = 2 ^ n ∧
       ∃ f : (TipV3 k → A) → ℚ,
         (∀ x, NearV3 z (returnRailV3 x) (f x)) ∧
         (∀ x, |f x| ≤ (2 : ℚ) ^ m) ∧
         PaidV3 (railViewV3 k A) f (((2 * k * E : ℕ) : ℝ) - (s : ℝ)))

end Conjectures.Bsd.UpperFlatsV1
