import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureExportErUpperMegaA

/-!
Faithful non-proxy, exfalso-free interfaces for Ballet, Assembly (Layout, Deliver,
Air, Sink), and Down (Activate, Test, Finish) anchored directly on SeedPlace
(Divisor with consistent and realized fields), SeedEc.Env, and
SeedTests.Window.CellTests (exact width = 1/10, Color = Nat.Primes -> Bool,
spin = true for CellShort, spin = true/false and U = X^(k+3), P.n = 1 for CellLong).

Fixes eliminated:
- No width = 1/100 or spin = false proxy (unlike RcBalletMega.Window).
- No unbounded real parameter c in Layout.Bound (unlike ErUpperMegaA.Assembly.Layout.Bound).
- No missing finite-radius realization or consistency in Divisor (unlike ErUpperMegaA.Divisor).
- No Vsec empty-box exfalso hole (unlike ClosureErDownFinishHwTests on ErUpperMegaA.Station).
- No boolean-copy non-metric or missing-step exfalso hole (unlike ClosureErBalletPerformanceOfRun
  and Refute5578a43c8b4a3342a9f2a6f9).

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
No extra declarations of proof or typeclass kind appear in this module.
-/

noncomputable section

namespace Conjectures.Bsd.PatchUpperFaithfulV2.TrueAir

open Filter Real MeasureTheory
open scoped Topology
open Conjectures.Bsd.SeedTests
open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.ScaleSeq

/-! ## Section 1: Verified SeedPlace Divisor and PlaceAPI (with realized & consistent) -/

abbrev DivisorV2 (K : Type*) [Field K] := Conjectures.Bsd.SeedPlace.Divisor K
abbrev PlaceAPIV2 := Conjectures.Bsd.SeedPlace.PlaceAPI

/-! ## Section 2: Faithful Assembly (Recipe, Strip, Return, Layout, Gear, AirBudget) -/

namespace Assembly

/-- Game-global parameters matching RankCircuits/Assembly/Recipe.lean. -/
structure Recipe where
  rank : Bool
  N : ℕ
  η : ℝ
  pos : 1 ≤ N
  test : rank = false → N = 1
  jitter : 0 < η
  small : η ≤ 1 / 10
  integer : ∃ k : ℕ, η = (2 * k : ℝ)⁻¹

def Recipe.fee (d : Recipe) : ℝ := if d.rank then d.η ^ 2 else 1

/-- Single strip profile matching RankCircuits/Assembly/Recipe.lean. -/
structure Strip where
  x : ℝ
  ℓ : ℝ
  m : ℝ
  C : ℝ
  b : ℝ
  σ : ℝ
  pos : 0 < ℓ
  short : ℓ ≤ 1 / 10
  weight : 0 < m
  clip : 0 < C
  bank : 1000 * (1 + C) ≤ b
  sign : σ = 1 ∨ σ = -1

def Strip.band (q : Strip) : Set ℝ := Set.Ioc q.x (q.x + q.ℓ)
def Strip.f (q : Strip) (x : ℝ) : ℝ := q.m * exp (q.x - x)
def Strip.clipAt (q : Strip) (x : ℝ) : ℝ := q.C * exp ((x - q.x) / 2)
def Strip.bankAt (q : Strip) (x : ℝ) : ℝ := q.b * exp ((x - q.x) / 2)
def Strip.taxLog (q : Strip) (d : Recipe) : ℝ := log (2 * (d.N : ℝ) / (d.η * q.ℓ))
def Strip.tail (q : Strip) : ℝ := ((1 + q.C) ^ 2)⁻¹
def Strip.diag (q : Strip) (d : Recipe) : ℝ := q.ℓ * (q.b * q.m) ^ 2 * q.taxLog d
def Strip.lin (q : Strip) (d : Recipe) : ℝ :=
  q.ℓ * q.m * q.b * (q.b / (d.N : ℝ) + q.tail + √d.η)
def Strip.cost (q : Strip) (d : Recipe) : ℝ := (d.N : ℝ) * q.diag d + q.lin d + d.fee
def Strip.mass (q : Strip) : ℝ := ∫ x in q.band, q.f x
def Strip.moment (q : Strip) (a : ℝ) : ℝ := ∫ x in q.band, q.f x * q.bankAt x * exp (a * x)
def Strip.meet (q q' : Strip) (p : Window.PPIdx) : Set ℝ :=
  {x | x ∈ q.band ∧ x + Window.shift p ∈ q'.band}

def Strip.pay (q q' : Strip) (d : Recipe) (h x y u v : ℝ) : ℝ :=
  q.f x * q'.f y *
    (q.bankAt x * q'.bankAt y +
      h * (Window.clip (q.clipAt x) u * Window.clip (q'.clipAt y) v) +
      d.η ^ 2 / 3 * (Window.clip (q.clipAt x / d.η) u * Window.clip (q'.clipAt y / d.η) v))

def Strip.reward (q q' : Strip) (d : Recipe)
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Window.Tracks S θ) (χ : Window.Color) (p : Window.PPIdx) : ℝ :=
  Window.weight p * ∫ z, q.pay q' d (q.σ * q'.σ * Window.hue χ p)
    z.1 (z.1 + Window.shift p) z.2.1 (Window.rot (Window.ppAngle θ p) z.2).1
    ∂R.strip p.1 (q.meet q' p)

/-- Hyperbolic chamber parameters matching RankCircuits/Assembly/Gain.lean. -/
structure Param where
  h : ℝ
  v : ℝ
  θ : ℝ
  c : ℝ

def Param.x (r m v : ℝ) : Param := ⟨r / m, v, 0, 0⟩
def Param.y (v : ℝ) : Param := ⟨0, v, 0, 0⟩
def Param.shear (p : Param) (k : ℝ) : Param := ⟨p.h, p.v, p.θ + k, p.c⟩

def Param.dsq (r : ℝ) (p q : Param) : ℝ :=
  r * ((p.h - q.h) ^ 2 + (p.v - q.v) ^ 2) +
  exp (p.v - p.h) * (p.θ - q.θ) ^ 2

def Param.gain (r m v k : ℝ) : ℝ :=
  let t := (Param.x r m 0).shear k
  m / 2 * (Param.dsq r t (Param.y v) - Param.dsq r t (Param.x r m v) -
    Param.dsq r (Param.x r m v) (Param.y v))

def Param.ρ (r : ℝ) (p q : Param) : ℝ := √(Param.dsq r p q)
def Param.L (r : ℝ) (p : Param) : ℝ := r * (p.h ^ 2 + p.v ^ 2 + p.θ ^ 2)

structure Gear (r : ℝ) where
  m : ℝ
  hm : 1 ≤ m
  v : ℝ
  g : ℝ
  hg : 0 < g
  bracket : ∀ᶠ k in nhds (0 : ℝ), g * k ^ 2 ≤ Param.gain r m v k

def Gear.charge {r : ℝ} (G : Gear r) : ℝ :=
  G.m * r * (exp (2 / G.m) - 1)

/-- Return prime data matching RankCircuits/Assembly/Layout.lean. -/
structure Return where
  p : Nat.Primes
  k : ℕ
  ζ : ℝ
  hk : 0 < k
  sign : ζ = 1 ∨ ζ = -1

def Return.gap (e : Return) : ℝ := 2 * (e.k : ℝ) * Window.logp e.p

def Return.error (e : Return) (d : Recipe) (θ : Nat.Primes → ℝ) : ℝ :=
  √(1 + e.ζ * cos (2 * (e.k : ℝ) * θ e.p)) + (1 - e.ζ) / 2 * d.η

structure Return.Pair (e : Return) (q q' : Strip) : Prop where
  x : q'.x = q.x - e.gap
  ℓ : q'.ℓ = q.ℓ
  m : q'.m = q.m * exp (-e.gap / 2)
  C : q'.C = q.C
  b : q'.b = q.b
  σ : q'.σ = e.ζ * q.σ

structure Step (I : Type) where
  q : Window.PPIdx
  low : I
  high : I

/-- Exact Layout matching RankCircuits/Assembly/Layout.lean (no unbounded c). -/
structure Layout (I E : Type) where
  d : Recipe
  ret : Return
  slot : I × Bool → Strip
  step : E → Step (I × Bool)

structure Layout.Legal {I E : Type} (L : Layout I E) (S : Set Nat.Primes) : Prop where
  prime : L.ret.p ∈ S
  pairs : ∀ i, L.ret.Pair (L.slot (i, false)) (L.slot (i, true))
  rank : L.d.rank = true → L.ret.ζ = 1 ∧ ∀ j, (L.slot j).σ = 1
  separate : ∀ j j' x, x ∈ (L.slot j).band → x ∈ (L.slot j').band → j = j'
  span : ∀ i j, (L.slot (i, false)).x + (L.slot (i, false)).ℓ <
    (L.slot (j, false)).x + Window.logp L.ret.p
  edges : ∀ a, (L.step a).q.1 ∈ S ∧ (L.step a).q.1 ≠ L.ret.p
  injective : Function.Injective L.step
  route : ∀ a b, (L.step a).q.1 = (L.step b).q.1 →
    (L.step a).low ≠ (L.step b).high ∧
    ((L.step a).low = (L.step b).low ∨ (L.step a).high = (L.step b).high →
      (L.step a).q = (L.step b).q)

def Layout.reward {I E : Type} [Fintype E] (L : Layout I E)
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Window.Tracks S θ) (χ : Window.Color) : ℝ :=
  ∑ a : E, (L.slot (L.step a).low).reward (L.slot (L.step a).high) L.d R χ (L.step a).q

def Layout.moment {I E : Type} [Fintype I] (L : Layout I E) (a : ℝ) : ℝ :=
  ∑ j : I × Bool, (L.slot j).moment a

def Layout.cover {I E : Type} [Fintype I] (L : Layout I E) : ℝ :=
  L.moment (-1 / 2) * L.moment (1 / 2)

def Layout.mass {I E : Type} [Fintype I] (L : Layout I E) : ℝ :=
  ∑ j : I × Bool, (L.slot j).mass

def Layout.cost {I E : Type} [Fintype I] (L : Layout I E) : ℝ :=
  ∑ j : I × Bool, (L.slot j).cost L.d

def Layout.debit {I E : Type} [Fintype I] {r : ℝ} (L : Layout I E) (G : Gear r) : ℝ :=
  if L.d.rank then (2 - 2 / (L.d.N : ℝ)) * G.g * L.mass else 0

/-- Exact Layout.Bound matching RankCircuits/Assembly/Layout.lean:123-128. -/
def Layout.Bound {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Window.Tracks S θ) (χ : Window.Color) (K : ℝ) : Prop :=
  L.reward R χ - L.cover ≤
    G.charge * (1 + 30 / (L.d.N : ℝ)) - L.debit G +
    K * (L.cost + L.ret.error L.d θ * L.cover)

def Budget {r : ℝ} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (G : Gear r) (R : Window.Tracks S θ) (χ : Window.Color) (K : ℝ) : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] (L : Layout I E),
    L.Legal S → (L.d.rank = true → χ = Window.clear) → L.Bound G R χ K

def Budgets (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Window.Color) (r : ℝ) : Prop :=
  ∀ G : Gear r, ∃ (R : Window.Tracks S θ) (K : ℝ),
    1 ≤ K ∧ Budget G R Window.clear K ∧ Budget G R χ K

def airspace (e : Conjectures.Bsd.SeedEc.Env) : Set Nat.Primes :=
  {p : Nat.Primes | p ∉ e.bad}

def AirBudgetV2 (e : Conjectures.Bsd.SeedEc.Env) : Prop :=
  Budgets (airspace e) e.θ e.flip (e.r : ℝ)

def AirBudgetDeliversCellTestsV2 : Prop :=
  ∀ (e : Conjectures.Bsd.SeedEc.Env),
    AirBudgetV2 e →
    ∀ (r : ℕ), (r = 0 ∨ r = e.r ∧ e.Untwisted) →
    ∀ T : Set Nat.Primes, Tᶜ.Finite →
      ∃ S ⊆ T, Sᶜ.Finite ∧ Window.CellTests S e.θ e.flip r

end Assembly

/-! ## Section 3: Metric/isometry-coherent SpaceObjV2 and faithful BalletV2 -/

/-- Space object with genuine metric, invertible automorphism action, linear
coherence, and nonempty zero box, blocking empty-box and boolean-copy exfalso holes. -/
structure SpaceObjV2 (G : Scale) (κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G) where
  Carrier : Conjectures.Bsd.ErUpperMegaA.NSA.Obj.{0}
  dim : G.R
  dim_nonneg : 0 ≤ dim
  volumeUnit : G.R
  mass : G.R
  Sub : Type
  Flag : Type
  Aut : Type
  cut : Flag → HReal → Sub
  subDim : Sub → G.R
  subLe : Sub → Sub → Prop
  subInf : Sub → Sub → Sub
  subTop : Sub
  subBot : Sub
  subDelta : Sub → Sub → G.R
  subLeak : Sub → Sub → G.R
  box : Flag → HReal → Prop
  nd : Flag → Flag → G.R
  npair : Flag → Flag → G.R
  ntail : Flag → Flag → G.R → G.R
  ntr : Flag → G.R
  nudged : Flag → Flag → HReal → Prop
  fits : Flag → Scale → Prop
  scaleFlag : HReal → Flag → Flag
  addFlag : Flag → Flag → Flag
  segFlag : Flag → Flag → HReal → Flag
  moveAut : Aut → Flag → Flag
  autOne : Aut
  autMul : Aut → Aut → Aut
  autInv : Aut → Aut
  zeroFlag : Flag
  unitPt : Flag → G.R × G.R
  zero_box : ∀ c : HReal, 0 ≤ c → box zeroFlag c
  box_mono : ∀ f c d, c ≤ d → box f c → box f d
  nd_nonneg : ∀ f g, 0 ≤ (nd f g).val
  nd_self : ∀ f, (nd f f).val = 0
  nd_symm : ∀ f g, (nd f g).val = (nd g f).val
  nd_triangle : ∀ f g h, (nd f h).val ≤ (nd f g).val + (nd g h).val
  moveAut_one : ∀ f, moveAut autOne f = f
  moveAut_mul : ∀ a b f, moveAut (autMul a b) f = moveAut a (moveAut b f)
  moveAut_inv_left : ∀ a f, moveAut (autInv a) (moveAut a f) = f
  moveAut_inv_right : ∀ a f, moveAut a (moveAut (autInv a) f) = f
  moveAut_nd : ∀ a f g, (nd (moveAut a f) (moveAut a g)).val = (nd f g).val
  addFlag_zero : ∀ f, addFlag f zeroFlag = f
  scaleFlag_one : ∀ f, scaleFlag 1 f = f
  scaleFlag_zero : ∀ f, scaleFlag 0 f = zeroFlag
  segFlag_self : ∀ f t, segFlag f f t = f
  subDim_nonneg : ∀ U, 0 ≤ (subDim U).val
  subDim_bot : (subDim subBot).val = 0
  subLe_refl : ∀ U, subLe U U

def prodObjV2 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (V W : SpaceObjV2 G κ) : SpaceObjV2 G κ where
  Carrier := ProdObj V.Carrier W.Carrier
  dim := V.dim + W.dim
  dim_nonneg := add_nonneg V.dim_nonneg W.dim_nonneg
  volumeUnit := V.volumeUnit + W.volumeUnit
  mass := V.mass + W.mass
  Sub := V.Sub × W.Sub
  Flag := V.Flag × W.Flag
  Aut := V.Aut × W.Aut
  cut f u := (V.cut f.1 u, W.cut f.2 u)
  subDim s := V.subDim s.1 + W.subDim s.2
  subLe s t := V.subLe s.1 t.1 ∧ W.subLe s.2 t.2
  subInf s t := (V.subInf s.1 t.1, W.subInf s.2 t.2)
  subTop := (V.subTop, W.subTop)
  subBot := (V.subBot, W.subBot)
  subDelta s t := V.subDelta s.1 t.1 + W.subDelta s.2 t.2
  subLeak s t := V.subLeak s.1 t.1 + W.subLeak s.2 t.2
  box f c := V.box f.1 c ∧ W.box f.2 c
  nd f g := V.nd f.1 g.1 + W.nd f.2 g.2
  npair f g := V.npair f.1 g.1 + W.npair f.2 g.2
  ntail f g c := V.ntail f.1 g.1 c + W.ntail f.2 g.2 c
  ntr f := V.ntr f.1 + W.ntr f.2
  nudged f g c := V.nudged f.1 g.1 c ∧ W.nudged f.2 g.2 c
  fits f s := V.fits f.1 s ∧ W.fits f.2 s
  scaleFlag c f := (V.scaleFlag c f.1, W.scaleFlag c f.2)
  addFlag f g := (V.addFlag f.1 g.1, W.addFlag f.2 g.2)
  segFlag f g t := (V.segFlag f.1 g.1 t, W.segFlag f.2 g.2 t)
  moveAut a f := (V.moveAut a.1 f.1, W.moveAut a.2 f.2)
  autOne := (V.autOne, W.autOne)
  autMul a b := (V.autMul a.1 b.1, W.autMul a.2 b.2)
  autInv a := (V.autInv a.1, W.autInv a.2)
  zeroFlag := (V.zeroFlag, W.zeroFlag)
  unitPt f := ((V.unitPt f.1).1 + (W.unitPt f.2).1, (V.unitPt f.1).2 + (W.unitPt f.2).2)
  zero_box c hc := ⟨V.zero_box c hc, W.zero_box c hc⟩
  box_mono f c d hcd hf := ⟨V.box_mono f.1 c d hcd hf.1, W.box_mono f.2 c d hcd hf.2⟩
  nd_nonneg f g := add_nonneg (V.nd_nonneg f.1 g.1) (W.nd_nonneg f.2 g.2)
  nd_self f := show (V.nd f.1 f.1).val + (W.nd f.2 f.2).val = 0 by
    rw [V.nd_self, W.nd_self, add_zero]
  nd_symm f g := show (V.nd f.1 g.1).val + (W.nd f.2 g.2).val =
      (V.nd g.1 f.1).val + (W.nd g.2 f.2).val by rw [V.nd_symm, W.nd_symm]
  nd_triangle f g h := show (V.nd f.1 h.1).val + (W.nd f.2 h.2).val ≤
      ((V.nd f.1 g.1).val + (W.nd f.2 g.2).val) +
      ((V.nd g.1 h.1).val + (W.nd g.2 h.2).val) by
    linarith [V.nd_triangle f.1 g.1 h.1, W.nd_triangle f.2 g.2 h.2]
  moveAut_one f := Prod.ext (V.moveAut_one f.1) (W.moveAut_one f.2)
  moveAut_mul a b f := Prod.ext (V.moveAut_mul a.1 b.1 f.1) (W.moveAut_mul a.2 b.2 f.2)
  moveAut_inv_left a f := Prod.ext (V.moveAut_inv_left a.1 f.1) (W.moveAut_inv_left a.2 f.2)
  moveAut_inv_right a f := Prod.ext (V.moveAut_inv_right a.1 f.1) (W.moveAut_inv_right a.2 f.2)
  moveAut_nd a f g := show (V.nd (V.moveAut a.1 f.1) (V.moveAut a.1 g.1)).val +
      (W.nd (W.moveAut a.2 f.2) (W.moveAut a.2 g.2)).val =
      (V.nd f.1 g.1).val + (W.nd f.2 g.2).val by rw [V.moveAut_nd, W.moveAut_nd]
  addFlag_zero f := Prod.ext (V.addFlag_zero f.1) (W.addFlag_zero f.2)
  scaleFlag_one f := Prod.ext (V.scaleFlag_one f.1) (W.scaleFlag_one f.2)
  scaleFlag_zero f := Prod.ext (V.scaleFlag_zero f.1) (W.scaleFlag_zero f.2)
  segFlag_self f t := Prod.ext (V.segFlag_self f.1 t) (W.segFlag_self f.2 t)
  subDim_nonneg U := add_nonneg (V.subDim_nonneg U.1) (W.subDim_nonneg U.2)
  subDim_bot := show (V.subDim V.subBot).val + (W.subDim W.subBot).val = 0 by
    rw [V.subDim_bot, W.subDim_bot, add_zero]
  subLe_refl U := ⟨V.subLe_refl U.1, W.subLe_refl U.2⟩

structure HomV2 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (V W : SpaceObjV2 G κ) where
  image : V.Sub → W.Sub

structure CurveV2 (G : Scale) (κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G) where
  RoofH : Scale
  RoofH_pos : 0 < RoofH.v
  pays : Conjectures.Bsd.ErUpperMegaA.NSA.Obj.{0}
  Bundle : SpaceObjV2 G κC → (Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV2 G κH) → Type
  bundleHeight : ∀ {V V'}, Bundle V V' → V.Flag → G.R
  bundlePair : ∀ {V V'}, Bundle V V' → Bundle (prodObjV2 V V) V'
  bundleD : ∀ {V V'}, Bundle V V' → V.Sub → G.R
  bundleD_bot : ∀ {V V'} (b : Bundle V V'), (bundleD b V.subBot).val = 0
  bundleHeight_nonneg : ∀ {V V'} (b : Bundle V V') (f : V.Flag), 0 ≤ (bundleHeight b f).val
  bundleSpec : ∀ {V V'}, Bundle V V' → Conjectures.Bsd.ErUpperMegaA.Square.Swatch →
    Conjectures.Bsd.ErUpperMegaA.Square.HPrime → V.Sub → G.R → Prop
  bundleRefund : ∀ {V V'}, Bundle V V' → Conjectures.Bsd.ErUpperMegaA.Square.Swatch →
    Conjectures.Bsd.ErUpperMegaA.Square.HPrime → V.Sub → V.Sub → G.R
  graded : Prop
  compact : Prop

namespace BalletV2

abbrev Recipe := Conjectures.Bsd.ErUpperMegaA.Ballet.Recipe
abbrev Strip := Conjectures.Bsd.ErUpperMegaA.Ballet.Strip
abbrev Dir := Conjectures.Bsd.ErUpperMegaA.Ballet.Dir
abbrev Card := Conjectures.Bsd.ErUpperMegaA.Ballet.Card

structure SpinV2 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (V : SpaceObjV2 G κ) where
  base : V.Flag
  run : (HNat → HReal) → V.Flag

structure PlayV2 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (d : Recipe) (q : Strip) (ε : HReal) (V : SpaceObjV2 G κ) where
  P : V.Flag
  y : SpinV2 V
  x : SpinV2 V
  M : ℕ → V.Aut
  vote : ℕ → V.Flag
  sorted : ℕ → Dir → (prodObjV2 V V).Flag
  setting : ℕ → ℝ → Dir → (prodObjV2 V V).Flag → Prop

def feeV2 {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {C : CurveV2 G κC κH} {V : SpaceObjV2 G κC}
    {V' : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV2 G κH}
    (a : C.Bundle V V') (ε : HReal) (F : V.Flag) : HReal :=
  (C.bundleHeight a F).val / (G.res ε).val

def costV2 {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {C : CurveV2 G κC κH} {V : SpaceObjV2 G κC}
    {V' : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV2 G κH}
    (a : C.Bundle V V') (ε : HReal) (m : ℝ) (F U : V.Flag) : HReal :=
  feeV2 a ε F + (G.ofReal (m / 2)).val * (V.nd F U).val ^ 2

def SpanV2 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (V : SpaceObjV2 G κ) (X Y : V.Flag) (e : ℝ) : Prop :=
  (V.nd X Y).val ≤ std e

def PlayV2.Y {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (u : HReal) : V.Flag :=
  p.y.run (fun _ => Conjectures.Bsd.ErUpperMegaA.Ballet.tempo d ε * u)

def PlayV2.X {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (u : HReal) : V.Flag :=
  p.x.run (fun _ => Conjectures.Bsd.ErUpperMegaA.Ballet.tempo d ε * u)

def PlayV2.center {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (r : d.Reg) : V.Flag :=
  V.moveAut (p.M (Conjectures.Bsd.ErUpperMegaA.Ballet.no r)) p.y.base

def PlayV2.ante {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (r : d.Reg) : V.Flag :=
  V.moveAut (p.M (Conjectures.Bsd.ErUpperMegaA.Ballet.no r)) p.x.base

def PlayV2.post {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) : d.Reg → V.Flag
  | .none => if d.rank then V.moveAut (p.M 0) (p.x.run (fun _ => ε)) else p.ante .none
  | .some j => p.ante (.some j)

def PlayV2.goal {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (j : d.RunIdx) : V.Flag :=
  V.moveAut (p.M (Conjectures.Bsd.ErUpperMegaA.Ballet.no (.some j)))
    (p.vote (Conjectures.Bsd.ErUpperMegaA.Ballet.no (.some j)))

structure PlayV2.Packs {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (z : G.R) : Prop where
  box : V.box p.P (1 / 2)
  y_zero : p.y.run (fun _ => 0) = p.y.base
  x_zero : p.x.run (fun _ => 0) = p.x.base
  y_trace : ∀ u : HReal, Grow 2 u 1 → V.ntr (p.y.run (fun _ => u)) = V.ntr p.y.base
  x_trace : ∀ u : HReal, Grow 2 u 1 → V.ntr (p.x.run (fun _ => u)) = V.ntr p.x.base
  y_neutral : ∀ u : HReal, Grow 2 u 1 → Much 2 (V.npair p.P (p.y.run (fun _ => u))).val 1
  x_neutral : ∀ u : HReal, Grow 2 u 1 → Much 2 (V.npair p.P (p.x.run (fun _ => u))).val 1
  z_pos : 0 < z.val

structure PlayV2.Angle {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (K : ℝ) : Prop where
  line : ∃ A : ℝ, 0 ≤ A ∧ A ≤ K ∧ ∀ u v : HReal, Grow 2 u 1 → Grow 2 v 1 →
    AlmostEq 2 (V.nd (p.Y u) (p.Y v)).val ((G.ofReal (A * q.δ d)).val * (G.res |u - v|).val)
  tail : ∀ s c : ℝ, IsSign s → 0 < c →
    (V.ntail (p.Y (std s)) (p.Y 0) (G.ofReal (-(q.δ d * c)))).val ≤
      std (q.δ d * (K / (1 + c) ^ 2)) ∧
    (V.ntail (p.Y 0) (p.Y (std s)) (G.ofReal (-(q.δ d * c)))).val ≤
      std (q.δ d * (K / (1 + c) ^ 2))
  lipschitz : ∀ u v : HReal, Grow 2 u 1 → Grow 2 v 1 →
    AlmostLE 2 (V.nd (p.X u) (p.X v)).val ((G.ofReal (K * q.δ d)).val * (G.res |u - v|).val)
  switch : ∀ j : ℕ, j < d.N →
    ((V.nd (p.Y j) (p.X (j + 1))).val ^ 2 - (V.nd (p.Y j) (p.X j)).val ^ 2) ≤
      std (K * (q.δ d) ^ 2)

/-- Faithful Gate matching RankCircuits/Torque/Ballet/Seams.lean:169-174. -/
structure PlayV2.Gate {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (j : ℕ) (R : (prodObjV2 V V).Flag) : Prop where
  box : (prodObjV2 V V).box R 4
  size : ∀ D : Dir, AlmostLE 2 ((prodObjV2 V V).npair R R).val
    ((prodObjV2 V V).npair (p.sorted j D) (p.sorted j D)).val
  match_pair : ∀ (k : ℝ) (D : Dir) (S T : (prodObjV2 V V).Flag),
    p.setting j k D S → p.setting j k D T →
    AlmostEq 2
      (((prodObjV2 V V).npair R S).val - ((prodObjV2 V V).npair R T).val)
      (((prodObjV2 V V).npair (p.sorted j D) S).val -
        ((prodObjV2 V V).npair (p.sorted j D) T).val)

structure PlayV2.Quota {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {C : CurveV2 G κC κH} {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κC}
    {V' : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV2 G κH}
    (p : PlayV2 d q ε V) (a : C.Bundle V V') (K : ℝ) : Prop where
  gate : ∀ j : ℕ, 0 < j → j ≤ d.N →
    ∃ R : (prodObjV2 V V).Flag, p.Gate j R ∧
      feeV2 (C.bundlePair a) ε R ≤ std (K * q.premium d)
  ramp : ∀ j : ℕ, 0 < j → j ≤ d.N →
    feeV2 a ε (V.moveAut (p.M j) p.P) ≤ std (K * q.premium d)
  jitter : ∀ (j : ℕ) (s : ℝ), j ≤ d.N → IsSign s →
    feeV2 a ε (V.moveAut (p.M j) p.P) ≤ std (K * q.premium d)

structure FloorV2 {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    (C : CurveV2 G κC κH) (V : SpaceObjV2 G κC) (ε : HReal) : Prop where
  pos : 0 < ε
  small : Grow 2 ε 1
  inv : C.RoofH.Mod ε⁻¹
  large : Scale.lt (QS 400000) G
  dim_pos : 0 < V.dim.val
  dim : AlmostLE (G.res C.RoofH.v).val V.dim.val 1
  inv_dim : AlmostLE (G.res C.RoofH.v).val 1 V.dim.val

structure FitV2 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (z : G.R) (K : ℝ) : Prop where
  small : Grow 2 ε 1
  large : Scale.lt (QS 400000) G
  wide : (G.res G.v⁻¹).val ≤ V.dim.val
  pack : p.Packs z
  angle : p.Angle K
  one : 1 ≤ K

abbrev TickOpV2 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {V : SpaceObjV2 G κ} (d : Recipe) : Type :=
  d.RunIdx → (prodObjV2 V V).Flag → ℝ → ℝ → (prodObjV2 V V).Flag → (prodObjV2 V V).Flag

def openingV2 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (rampAmt : d.RunIdx → ℝ) (S : ℕ → V.Flag) (r : d.RunIdx) :
    (prodObjV2 V V).Flag :=
  (V.moveAut (p.M (r.val + 1)) (V.addFlag p.y.base (V.scaleFlag (std (rampAmt r)) p.P)),
    V.moveAut (p.M 0) (S r.val))

def endingV2 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (S : ℕ → V.Flag) (r : d.RunIdx) :
    (prodObjV2 V V).Flag :=
  (p.goal r, V.moveAut (p.M 0) (S (r.val + 1)))

/-- Faithful Play.Run matching RankCircuits/Torque/Ballet/Run.lean:69-77 (with step closure). -/
structure RunV2 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (K : ℝ) (tick : TickOpV2 (V := V) d)
    (rampAmt : d.RunIdx → ℝ) (S : ℕ → V.Flag) : Prop where
  zero : SpanV2 V (S 0) p.y.base 0
  approx : ∀ k : ℕ, k ≤ d.N →
    SpanV2 V (S k) (p.Y (std (Conjectures.Bsd.ErUpperMegaA.Ballet.φ d k)))
      (20 * Conjectures.Bsd.ErUpperMegaA.Ballet.room d q K)
  approach : ∀ (r : d.RunIdx) (W : (prodObjV2 V V).Flag), p.Gate (r.val + 1) W →
    ∀ (reach : ℝ → (prodObjV2 V V).Flag → Prop),
    (∃ X, reach 0 X ∧ SpanV2 (prodObjV2 V V) X (openingV2 p rampAmt S r) 0) →
    (∀ t u, t ≤ u → ∀ X, reach t X → reach u X) →
    (∀ t h, 0 ≤ t → 0 < h → t + h ≤ q.C →
      ∀ X, reach t X → reach (t + h) (tick r W t h X)) →
    ∀ e : ℝ, 0 < e →
    ∃ X, reach q.C X ∧ SpanV2 (prodObjV2 V V) X (endingV2 p S r) e

def PlayV2.Perform {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {C : CurveV2 G κC κH} {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κC}
    {V' : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV2 G κH}
    (p : PlayV2 d q ε V) (a : C.Bundle V V') (m K : ℝ) : Prop :=
  ∀ F : d.Reg → V.Flag, (∀ r, V.fits (F r) C.RoofH) →
    (∀ r, Much 2 (V.nd (F r) (p.center r)).val 1) →
    ∃ T : d.Reg → V.Flag,
      (∀ r, V.nudged (T r) (F r) (std (Conjectures.Bsd.ErUpperMegaA.Ballet.budget q r))) ∧
      (∀ j, Much 2 (V.nd (T (.some j)) (p.goal j)).val 1) ∧
      (∑ r : d.Reg, (costV2 a ε m (T r) (p.post r) - costV2 a ε m (F r) (p.ante r))) ≤
        std (K * q.loss d)

structure RunMachineV2 {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) (K : ℝ) (tick : TickOpV2 (V := V) d)
    (rampAmt : d.RunIdx → ℝ) : Prop where
  exists_chain :
    ∃ S : ℕ → V.Flag,
      SpanV2 V (S 0) p.y.base 0 ∧
      (∀ k : ℕ, k ≤ d.N →
        SpanV2 V (S k) (p.Y (std (Conjectures.Bsd.ErUpperMegaA.Ballet.φ d k)))
          (20 * Conjectures.Bsd.ErUpperMegaA.Ballet.room d q K)) ∧
      (∀ (r : d.RunIdx) (W : (prodObjV2 V V).Flag), p.Gate (r.val + 1) W →
        ∀ e : ℝ, 0 < e →
        ∃ (k : ℕ) (X₀ : (prodObjV2 V V).Flag) (tSeq hSeq : ℕ → ℝ),
          SpanV2 (prodObjV2 V V) X₀ (openingV2 p rampAmt S r) 0 ∧
          tSeq 0 = 0 ∧
          (∀ i : ℕ, i < k →
            0 ≤ tSeq i ∧ 0 < hSeq i ∧ tSeq i + hSeq i ≤ q.C ∧
            tSeq (i + 1) = tSeq i + hSeq i) ∧
          tSeq k ≤ q.C ∧
          SpanV2 (prodObjV2 V V)
            (Nat.rec (motive := fun _ => (prodObjV2 V V).Flag) X₀
              (fun i X => tick r W (tSeq i) (hSeq i) X) k)
            (endingV2 p S r) e)

def BalletRunTheoremV2 : Prop :=
  ∀ {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) {z : G.R} {K : ℝ}
    (tick : TickOpV2 (V := V) d) (rampAmt : d.RunIdx → ℝ),
    FitV2 p z K → RunMachineV2 p K tick rampAmt →
    ∃ S : ℕ → V.Flag, RunV2 p K tick rampAmt S

def BalletTheoremV2 : Prop :=
  ∀ m : ℝ, 0 < m → ∀ K : ℝ, 1 ≤ K → ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ {G : Scale} {κC κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
      {C : CurveV2 G κC κH} {V : SpaceObjV2 G κC}
      {V' : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV2 G κH}
      {d : Recipe} {q : Strip} {ε : HReal}
      (p : PlayV2 d q ε V) {z : G.R} (a : C.Bundle V V'),
      FloorV2 C V ε → p.Packs z → p.Angle K → p.Quota a K → p.Perform a m K'

def BalletPerformanceOfRunV2 : Prop :=
  (∀ {G : Scale} {κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G}
    {d : Recipe} {q : Strip} {ε : HReal} {V : SpaceObjV2 G κ}
    (p : PlayV2 d q ε V) {z : G.R} {K : ℝ},
    FitV2 p z K →
    ∃ (tick : TickOpV2 (V := V) d) (rampAmt : d.RunIdx → ℝ),
      RunMachineV2 p K tick rampAmt) →
  BalletRunTheoremV2 →
  BalletTheoremV2

def BalletRunAndPerformanceV2 : Prop :=
  BalletRunTheoremV2 ∧ BalletPerformanceOfRunV2

end BalletV2

/-! ## Section 4: Faithful StationV2, VF.ProducerV2, CabV2, and Down.Finish over SeedEc/SeedTests -/

structure StationV2 where
  G : Scale
  u : Scale
  d : Scale
  r : Scale
  κ : Conjectures.Bsd.ErUpperMegaA.HX.Sig G
  κH : Conjectures.Bsd.ErUpperMegaA.HX.Sig G
  X : Conjectures.Bsd.ErUpperMegaA.Square.Slot → SpaceObjV2 G κ
  Vsec : HReal → SpaceObjV2 G κ
  Hobj : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → SpaceObjV2 G κH
  curve : CurveV2 G κ κH
  n : HReal
  q : Conjectures.Bsd.ErUpperMegaA.Square.HPrime
  dg : HReal
  primes : Conjectures.Bsd.ErUpperMegaA.NSA.Obj.{0}
  Has : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → Prop
  Ram : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → Prop
  diff : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → HReal
  price : HReal → HReal
  scalar : HReal → HReal
  fare : Conjectures.Bsd.ErUpperMegaA.Square.HPrime → HInt → HReal
  ht : HReal → HReal
  slotBundle : ∀ s : Conjectures.Bsd.ErUpperMegaA.Square.Slot,
    HReal → Conjectures.Bsd.ErUpperMegaA.Square.Swatch → curve.Bundle (X s) Hobj
  secBundle : ∀ b : HReal, curve.Bundle (Vsec b) Hobj
  ver : ∀ s, HReal → HomV2 (X s) (X s)
  ev : ∀ s b, HomV2 (Vsec b) (X s)
  vx : ∀ x y, HReal → HomV2 (Vsec x) (Vsec y)
  res : ∀ s t, HomV2 (X s) (X t)
  Stable : ∀ s, Scale → (X s).Sub → Prop
  ScalarStable : ∀ s, Scale → (X s).Sub → Prop
  Live : Conjectures.Bsd.ErUpperMegaA.Square.Slot → Prop
  Pairing : Conjectures.Bsd.ErUpperMegaA.Square.Slot →
    Conjectures.Bsd.ErUpperMegaA.Square.Slot →
    Conjectures.Bsd.ErUpperMegaA.Square.HPrime → HNat → Prop
  moveAut : ∀ {s}, (X s).Aut → (X s).Flag → (X s).Flag
  tax : Conjectures.Bsd.ErUpperMegaA.Square.Slot → HReal
  solvent : Prop
  pocket : Prop
  warm : Prop
  gridAction : Prop
  stable_zero : ∀ s m u, Stable s m ((X s).cut (X s).zeroFlag u)
  cut_zero : ∀ s u, (X s).cut (X s).zeroFlag u = (X s).subBot
  cut_zeroK : ∀ x u, (Vsec x).cut (Vsec x).zeroFlag u = (Vsec x).subBot
  res_bot : ∀ s t, (res s t).image (X s).subBot = (X t).subBot
  subLeak_bot : ∀ s, ((X s).subLeak (X s).subBot (X s).subBot).val = 0

structure DomeV2 (E : Conjectures.Bsd.SeedEc.Env) where
  coord : Fin E.r → ℝ
  shear : ℝ
  charge : ℝ
  diagonal : Prop

structure FilingV2 where
  E : Conjectures.Bsd.SeedEc.Env
  effective : Prop
  Spect : Conjectures.Bsd.ErUpperMegaA.NSA.Obj.{0}
  even : Prop
  spect_mod : gS.Mod (hlog (hnatToReal (hcard Spect)))
  K0 : HReal
  bound_K0 : 1 ≤ K0 ∧ Grow 2 K0 1
  params : StationV2

structure ArchiveV2 extends FilingV2 where
  main : StationV2
  vf : StationV2
  torque : StationV2
  rankR_eq : 0 < main.G.v
  main_E : Prop

abbrev ArchiveV2.Air (z : ArchiveV2) : Type :=
  Conjectures.Bsd.ErUpperMegaA.Pas.HP z.Spect
    (Conjectures.Bsd.ErUpperMegaA.Pas.Cabin (QN 2) (fixed (Fin z.E.r → Bool)))

structure VFOutputV2 (z : ArchiveV2) where
  Y : ∀ s, (z.main.X s).Flag
  K : ∀ x, (z.main.Vsec x).Flag

def hiSlotV2 : Conjectures.Bsd.ErUpperMegaA.Square.Slot :=
  ⟨1, 2, 1, by norm_num, by norm_num, by norm_num⟩

def VFReadyV2 (z : ArchiveV2) (X : (z.main.X hiSlotV2).Flag) : Prop :=
  (z.main.X hiSlotV2).box X amplitude ∧
  ∀ u : HReal, z.main.Stable hiSlotV2 (QS 31000000) ((z.main.X hiSlotV2).cut X u)

structure VFJunctionV2 (z : ArchiveV2) (o : VFOutputV2 z)
    (b : Conjectures.Bsd.ErUpperMegaA.Square.Slot →
      Conjectures.Bsd.ErUpperMegaA.Square.HPrime → z.main.G.R) : Prop where
  nonneg : ∀ {s}, s.Good pin → ∀ p, z.main.Has p → 0 ≤ (b s p).val
  sum : ∀ {s}, s.Good pin →
    AlmostLE z.main.G.v (b s z.main.q).val (Conjectures.Bsd.ErUpperMegaA.VF.allowance s)
  lowHigh : ∀ {L H s t : Conjectures.Bsd.ErUpperMegaA.Square.Slot}
    {p : Conjectures.Bsd.ErUpperMegaA.Square.HPrime} {k : HNat},
    L.Good pin → H.Good pin →
    Conjectures.Bsd.ErUpperMegaA.Square.Slot.le s L →
    Conjectures.Bsd.ErUpperMegaA.Square.Slot.le t H →
    Much 2 1 p.num → pin.Mod p.num → z.main.Pairing s t p k → ∀ u : HReal,
    let lCut := (z.main.X L).cut (o.Y L) u
    let hCut := (z.main.X H).cut (o.Y H) u
    ((z.main.X L).subLeak lCut lCut).val ≤ (b L p).val ∧
    ((z.main.X H).subLeak hCut hCut).val ≤ (b H p).val

/-- Faithful VF.Dawn over StationV2 (every Vsec x satisfies zero_box). -/
structure VFDawnV2 (z : ArchiveV2) (o : VFOutputV2 z) : Prop where
  onY : ∀ s, (z.main.X s).box (o.Y s) amplitude
  onK : ∀ x, (z.main.Vsec x).box (o.K x) amplitude
  stable31 : ∀ {s}, s.Good pin → ∀ u : HReal,
    z.main.Stable s (QS 31000000) ((z.main.X s).cut (o.Y s) u)
  res : ∀ {s t}, s.Good pin → t.Good pin →
    Conjectures.Bsd.ErUpperMegaA.Square.Slot.le t s → ∀ u : HReal,
    (z.main.res s t).image ((z.main.X s).cut (o.Y s) u) = (z.main.X t).cut (o.Y t) u
  length : ∀ {s t}, s.Good pin → t.Good pin → ∀ u : HReal,
    AlmostEq (z.main.G.res pin.v).val
      (((z.main.X s).subDim ((z.main.X s).cut (o.Y s) u)).val / s.mu)
      (((z.main.X t).subDim ((z.main.X t).cut (o.Y t) u)).val / t.mu)
  budget : ∀ {s}, s.Good pin → ∀ u : HReal,
    AlmostLE z.main.G.v
      (-(z.main.curve.bundleD (z.main.slotBundle s 0 ⟨fun _ => 0, True⟩)
        ((z.main.X s).cut (o.Y s) u)).val)
      (Conjectures.Bsd.ErUpperMegaA.VF.allowance s)
  junction : ∃ b, VFJunctionV2 z o b
  lengthK : ∀ {s x}, s.Good pin →
    Conjectures.Bsd.ErUpperMegaA.Square.Station.Wide x → ∀ u : HReal,
    AlmostEq (z.main.G.res gS.v).val
      (((z.main.Vsec x).subDim ((z.main.Vsec x).cut (o.K x) u)).val / x)
      (((z.main.X s).subDim ((z.main.X s).cut (o.Y s) u)).val / s.mu)
  budgetK : ∀ {x}, Conjectures.Bsd.ErUpperMegaA.Square.Station.Wide x → ∀ u : HReal,
    AlmostLE z.main.G.v
      (-(z.main.curve.bundleD (z.main.secBundle x) ((z.main.Vsec x).cut (o.K x) u)).val / x)
      (Q 4200)

def VFlowCostV2 (z : ArchiveV2) (s : Conjectures.Bsd.ErUpperMegaA.Square.Slot)
    (T : (z.main.X s).Flag) : HReal :=
  (z.main.curve.bundleHeight (z.main.slotBundle s 0 ⟨fun _ => 0, True⟩) T).val

def VFhighCostV2 (z : ArchiveV2) (X : (z.main.X hiSlotV2).Flag) : HReal :=
  (z.main.curve.bundleHeight (z.main.slotBundle hiSlotV2 0 ⟨fun _ => 0, True⟩) X).val

def VFoutlookV2 (z : ArchiveV2) (s : Conjectures.Bsd.ErUpperMegaA.Square.Slot)
    (X : (z.main.X hiSlotV2).Flag) (T : (z.main.X s).Flag) : HReal :=
  VFlowCostV2 z s T + (VFhighCostV2 z X) ^ 2 / 2

structure VFForecastV2 (z : ArchiveV2) (X : (z.main.X hiSlotV2).Flag) (o : VFOutputV2 z)
    (s : Conjectures.Bsd.ErUpperMegaA.Square.Slot) (F : (z.main.X s).Flag) : Prop where
  onDial : (z.main.X s).box F amplitude
  budget : ∀ u : HReal,
    -(z.main.curve.bundleD (z.main.slotBundle s 0 ⟨fun _ => 0, True⟩)
      ((z.main.X s).cut F u)).val / (wickRatio * s.nu) ≤ Q 4200
  near : AlmostEq (z.main.G.res mist.v).val ((z.main.X s).nd F (o.Y s)).val 0
  optimal : ∀ T : (z.main.X s).Flag, (z.main.X s).box T amplitude →
    AlmostLE (z.main.G.res mist.v).val (VFoutlookV2 z s X F) (VFoutlookV2 z s X T)

structure VFProducedV2 (z : ArchiveV2) (X : (z.main.X hiSlotV2).Flag)
    (o : VFOutputV2 z) : Prop extends VFDawnV2 z o where
  forecast : ∀ {s}, Conjectures.Bsd.ErUpperMegaA.Square.Station.Low s →
    ∃ F, VFForecastV2 z X o s F
  height : ∀ {x}, Conjectures.Bsd.ErUpperMegaA.Square.Station.Wide x →
    AlmostLE (z.main.G.res mist.v).val
      (z.main.curve.bundleHeight (z.main.secBundle x) (o.K x)).val
      (VFhighCostV2 z X)

def VFProducerV2 : Prop :=
  ∀ (z : ArchiveV2) (I : Conjectures.Bsd.ErUpperMegaA.NSA.Obj.{0})
    [Conjectures.Bsd.ErUpperMegaA.NSA.Testable I]
    (X : I.El → (z.main.X hiSlotV2).Flag),
    ∃ o : I.El → VFOutputV2 z, ∀ i, VFReadyV2 z (X i) → VFProducedV2 z (X i) (o i)

structure CabV2 (z : ArchiveV2) where
  swing : ∀ s, HNat → (z.main.X s).Aut
  calibrated : Prop
  air : z.Air
  Y : DomeV2 z.E → VFOutputV2 z
  dawn : ∀ {p : DomeV2 z.E}, VFDawnV2 z (Y p)
  sorted : Assembly.Gear (z.E.r : ℝ) → ℕ → BalletV2.Dir →
    (prodObjV2 (z.main.X hiSlotV2) (z.main.X hiSlotV2)).Flag
  setting : Assembly.Gear (z.E.r : ℝ) → ℕ → ℝ → BalletV2.Dir →
    (prodObjV2 (z.main.X hiSlotV2) (z.main.X hiSlotV2)).Flag → Prop

def CabV2.ret {z : ArchiveV2} (F : CabV2 z) (p : Assembly.Param) : VFOutputV2 z :=
  F.Y ⟨fun _ => p.h, p.θ, p.c, True⟩

def CabV2.lamp {z : ArchiveV2} (F : CabV2 z)
    (s : Conjectures.Bsd.ErUpperMegaA.Square.Slot) (p : Assembly.Param) : (z.main.X s).Flag :=
  (F.ret p).Y s

def CabV2.dance {z : ArchiveV2} (F : CabV2 z) (G : Assembly.Gear (z.E.r : ℝ))
    (d : BalletV2.Recipe) (q : BalletV2.Strip) (ε : HReal) :
    BalletV2.PlayV2 d q ε (z.main.X hiSlotV2) :=
  { P := F.lamp hiSlotV2 (Assembly.Param.y 0)
    y := ⟨F.lamp hiSlotV2 (Assembly.Param.y 0), fun _ => F.lamp hiSlotV2 (Assembly.Param.y 0)⟩
    x := ⟨F.lamp hiSlotV2 (Assembly.Param.x (z.E.r : ℝ) G.m 0),
      fun _ => F.lamp hiSlotV2 (Assembly.Param.x (z.E.r : ℝ) G.m 0)⟩
    M := fun _ => F.swing hiSlotV2 F.air.home
    vote := fun _ => F.lamp hiSlotV2 (Assembly.Param.y 0)
    sorted := F.sorted G
    setting := F.setting G }

def CabV2.Coupons {z : ArchiveV2} (F : CabV2 z) : Prop :=
  ∀ {s : Conjectures.Bsd.ErUpperMegaA.Square.Slot},
    Conjectures.Bsd.ErUpperMegaA.Square.Station.Needle s →
    ∀ p : Assembly.Param,
      AlmostLE 2
        ((z.main.curve.bundleD (z.main.slotBundle s 0 ⟨fun _ => 0, True⟩)
          ((z.main.X s).cut (F.lamp s p) 0)).val / (z.main.X s).volumeUnit.val)
        (std (1 + p.h ^ 2 + p.v ^ 2 + Assembly.Param.L (z.E.r : ℝ) p))

def CabV2.Choreography {z : ArchiveV2} (F : CabV2 z) : Prop :=
  ∀ G : Assembly.Gear (z.E.r : ℝ), ∃ K : ℝ, 1 ≤ K ∧
    ∀ (d : BalletV2.Recipe) (q : BalletV2.Strip) (ε : HReal),
      0 < ε → (F.dance G d q ε).Quota
        (z.main.slotBundle hiSlotV2 0 ⟨fun _ => 0, True⟩) K

structure CabV2.Lit {z : ArchiveV2} (F : CabV2 z) : Prop where
  pas : ∀ {s : Conjectures.Bsd.ErUpperMegaA.Square.Slot}, s.Good gS →
    ∀ p q : Assembly.Param,
      AlmostLE 2 ((z.main.X s).nd (F.lamp s p) (F.lamp s q)).val
        (std (Assembly.Param.ρ (z.E.r : ℝ) p q))
  coupons : F.Coupons
  calibrated : F.calibrated

def DownActivateV2 [PlaceAPIV2] : Prop :=
  ∀ z : ArchiveV2, z.effective → Nonempty z.Air → Nonempty (CabV2 z)

def DownFinishToFrozenHwTestsV2 : Prop :=
  ∀ [PlaceAPIV2],
    VFProducerV2 →
    (∀ {z : ArchiveV2} (F : CabV2 z), F.Coupons) →
    (∀ {z : ArchiveV2} (F : CabV2 z), F.Choreography) →
    BalletV2.BalletTheoremV2 →
    (∀ {z : ArchiveV2} (F : CabV2 z), F.Lit → F.Choreography →
      BalletV2.BalletTheoremV2 → Assembly.AirBudgetV2 z.E) →
    Assembly.AirBudgetDeliversCellTestsV2 →
    DownActivateV2 →
    Conjectures.Bsd.ErUpperMegaA.PNT.Effective →
    Conjectures.Bsd.SeedEc.Existence →
    (∀ (e : Conjectures.Bsd.SeedEc.Env), ∃ z : ArchiveV2, z.E = e ∧ z.effective ∧ Nonempty z.Air) →
    (∀ (e : Conjectures.Bsd.SeedEc.Env) (r : ℕ),
      (r = 0 ∨ r = e.r ∧ e.Untwisted) →
      ∀ T : Set Nat.Primes, Tᶜ.Finite →
        ∃ S ⊆ T, Sᶜ.Finite ∧ Window.CellTests S e.θ e.flip r)

end Conjectures.Bsd.PatchUpperFaithfulV2.TrueAir
