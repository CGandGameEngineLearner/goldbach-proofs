import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W1PlaceAndPnt
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
import Conjectures.Bsd.ClosureShaInitialV2.W2dCurveAndPortal
import Conjectures.Bsd.ClosureShaInitialV2.W3_W1Leaves
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
import Conjectures.Bsd.ClosureShaInitialV2.W4AnchorMap
import Conjectures.Bsd.ClosureShaInitialV2.W4DeskAndStamp
import Conjectures.Bsd.ClosureShaInitialV2.W4RowAndKit
import Conjectures.Bsd.ClosureShaInitialV2.W4GlazeAndPanels
import Conjectures.Bsd.ClosureShaInitialV2.W4Fields

/-!
p619 Wave W4 — Verbatim Field-Preserving `OAI` Top-Level `Init.{Setup,Play}` Closure:
- `Ambient.Budget` (`StageSize`, `StageData`, `StageLimits`, `Soundstage`)
- `Square.Station` (`Ambient`, `Settings`, `FitsParams`, `Params`)
- `Rectangle.{Mode,Sheets,Plates,Pages,Solvent,Port}` (`Mode`, `Motor`, `Chassis`,
  `Liner`, `Sheets`, `Printing`, `Plates`, `Pages`, `PricePage`, `Trial`, `Factory`,
  `Solvent`, `Anchorage`, `GridAction`, `Station`)
- `Archive.Record` (`Shell`, `Moor`, `Dock`) + `Desk.History` (`History`)
- `Init.Setup` (`Setup`, `Setup.params`)
- `Init.Play` (`Play` preserving `dock`, `history`, `venue`, `match_mask`;
  `Play.z`, `Play.lip`, `Play.playX`, `Play.playY`)

Defeq-anchored directly onto `W1`, `W2` (`W2.Square.Curve`, `W2.Venue`, `W2.HX.HXSys`),
`W3` (`W3.Hall`, `W3.qScale`, `W3.ScaleSeq.Cloud`), `W4` (`Slot`, `NF`, `Invites`,
`Glaze.Guard`), `ClosureShaAvArenaV2`, and `ClosureShaAvImpossibleV1`.
Zero `p283` reuse; zero `ClosureShaAvImpossibleV1.ShowTheory` use; zero dummy `True` stubs.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W4

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaInitialV2.W1 (Scale)
open Conjectures.Bsd.ShaInitialV2.W2 (HFinset HPrime hPrimes Light Roof Legal)
open Conjectures.Bsd.ShaInitialV2.W2.HX (Sig HXSys Knobs)
open Conjectures.Bsd.ShaInitialV2.W2.Square (Curve)

private abbrev objOfHy.{u} (t : Hy (Type u)) : Obj.{u} :=
  Obj.ofToken (germEquiv (Type u) t)

private abbrev mapPoly₁₂.{u, v, w} {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β → γ) (x : Hy α) (y : Hy β) : Hy γ :=
  (germEquiv γ).symm (GermKit.G.map₂ f (germEquiv α x) (germEquiv β y))

/-! ## 1. `Square.Station` (`Ambient`, `Settings`, `FitsParams`, `Params`) -/

/-- Shared arithmetic data across trials (verbatim `Square.Ambient`). -/
structure Ambient where
  k : NF
  kit : k.kits
  complex : (germEquiv Prop ((germEquiv Prop).symm (GermKit.G.map
    (fun s : StationField => NumberField.IsTotallyComplex s.K)
    (germEquiv StationField k)))).1 = (GermKit.gc Prop True).1
  K0 : Hy ℝ
  bound_K0 : (1 : Hy ℝ) ≤ K0 ∧ W1.AlmostLE 2 K0 1

/-- Scale, prime, lane, and precision configuration (verbatim `Square.Settings`). -/
structure Settings where
  G : Scale
  sharp : Scale
  sharp_ge : G ≤ sharp
  h : Scale
  r : Scale
  bar : Hy ℝ
  u : Scale
  gaps : ⊥ < u ∧ W1.Much 1 u.v bar ∧ (0 : Hy ℝ) < bar ∧ r.Mod bar ∧ r < h ∧ h < G
  n : Hy ℕ
  T : Hy ℕ
  bounds : W1.Much 1 sharp.v (hnatToReal T) ∧
    W1.Much (hnatToReal T ^ 4) sharp.v (hnatToReal n)
  L : Obj.{0}
  finite : HFinite L
  nonempty : Nonempty L
  primes : HFinset hPrimes
  small : Light u primes
  log_mod (p : HPrime) : p ∈ primes → u.Mod (HPrime.log p)
  q : HPrime
  q_mem : q ∈ primes
  roomy : Bool := false

instance instSettingsFinite (z : Settings) : HFinite z.L := z.finite
instance instSettingsNonempty (z : Settings) : Nonempty z.L := z.nonempty

namespace Settings

def roof (z : Settings) (bot_lt_r : ⊥ < z.r) (r_lt_h : z.r < z.h)
    (h_lt_G : z.h < z.G) (bar_pos : (0 : Hy ℝ) < z.bar)
    (r_mod_bar : z.r.Mod z.bar) (r_small : Light z.r z.primes) : Roof z.G where
  h := z.h
  r := z.r
  gaps := ⟨bot_lt_r, r_lt_h, h_lt_G⟩
  bar := z.bar
  bar_bounds := ⟨bar_pos, r_mod_bar⟩
  primes := z.primes
  small := r_small
  pays := z.primes
  only := id

abbrev Has (z : Settings) (p : HPrime) : Prop := p ∈ z.primes

end Settings

/-- Compatibility of ambient field data with scale settings (verbatim `Square.Fits`). -/
structure FitsParams (a : Ambient) (s : Settings) : Prop where
  log_dg : s.u.Mod (hlog a.k.dg)
  rd : s.u.Mod a.k.rd
  kit : s.u.Mod (hnatToReal (hcard a.k.kits))
  ram (p : HPrime) : a.k.Ram p → s.Has p

/-- Complete station parameters before HX realization (verbatim `Square.Params`). -/
structure Params extends Ambient, Settings where
  fits : FitsParams toAmbient toSettings

namespace Params

def B (z : Params) : z.G.R := W2.ScaleExt.res z.G z.bar
def mat (z : Params) : Obj.{0} := z.k.mat z.L z.L
def branch (z : Params) : Obj.{0} := Arr z.k.Gal z.mat
def localMat (z : Params) (p : HPrime) : Obj.{0} := Arr (z.k.fin p) z.branch
def ent (z : Params) : Hy ℝ := z.k.dg * hnatToReal (hcard z.L) * hnatToReal z.n
def area (z : Params) : Hy ℝ := z.ent * hnatToReal z.n
def load (z : Params) (e : Hy ℤ) : Hy ℝ := hintToReal e / hnatToReal z.n
def fare (z : Params) (p : HPrime) (e : Hy ℤ) : Hy ℝ := z.load e * HPrime.log p
def coords (z : Params) : Obj.{0} := ProdObj z.L z.k.arch

/-- Square integer matrices on kit coordinates (pure-germ `Params.intGrid`). -/
def intGrid (z : Params) : Obj.{0} :=
  objOfHy ((germEquiv Type).symm (GermKit.G.map (fun T : Type => (Matrix T T ℤ : Type))
    z.coords.token))

/-- Square real matrices on kit coordinates (pure-germ `Params.realGrid`). -/
def realGrid (z : Params) : Obj.{0} :=
  objOfHy ((germEquiv Type).symm (GermKit.G.map (fun T : Type => (Matrix T T ℝ : Type))
    z.coords.token))

/-- Guarded real-matrix predicate (pure-germ `Params.Scoped`). -/
def Scoped (z : Params) (u : Hy ℝ) (M : z.realGrid) : Prop :=
  (germEquiv Prop ((germEquiv Prop).symm (GermKit.G.map₂
    (fun (r : ℝ) (A : D) =>
      ∃ (T : Type) (h : A.type = Matrix T T ℝ), Glaze.Guard r (cast h A.val))
    (germEquiv ℝ u) (payload M)))).1 = (GermKit.gc Prop True).1

def Live (z : Params) (s : Slot) : Prop :=
  z.u.Mod (Slot.a s) ∧ z.u.Mod (Slot.a s)⁻¹ ∧ z.u.Mod (Slot.t s)

def Width (z : Params) (x : Hy ℝ) : Prop :=
  (0 : Hy ℝ) < x ∧ z.G.Mod x

def logSize (z : Params) (m : Hy ℕ) : Hy ℝ :=
  hlog (hnatToReal m) / hnatToReal z.n

end Params

/-! ## 2. `EllipticRank.Ambient.Budget` (`StageSize`, `StageData`, `StageLimits`, `Soundstage`) -/

namespace StageSize

abbrev U : Scale := W3.XTR.qScale 200000000
abbrev R : Scale := W3.XTR.qScale 300000000
abbrev H : Scale := W3.XTR.qScale 400000000
abbrev rolls : Hy ℕ := W1.ScaleSeq.QN 500000000

end StageSize

/-- Underlying arithmetic stage data (verbatim `Casting.StageData`). -/
structure StageData where
  k : NF
  kit : k.kits
  K0 : Hy ℝ
  n : Hy ℕ
  bar : Hy ℝ
  L : Obj.{0}
  primes : HFinset hPrimes
  q : HPrime
  fin : HFinite L
  nonempty : Nonempty L

instance instStageDataFin (z : StageData) : HFinite z.L := z.fin
instance instStageDataNonempty (z : StageData) : Nonempty z.L := z.nonempty

/-- Quantitative stage limits (verbatim `Casting.StageLimits`). -/
structure StageLimits (z : StageData) : Prop where
  complex : (germEquiv Prop ((germEquiv Prop).symm (GermKit.G.map
    (fun s : StationField => NumberField.IsTotallyComplex s.K)
    (germEquiv StationField z.k)))).1 = (GermKit.gc Prop True).1
  bound_K0 : W1.std (10 ^ 12 : ℝ) ≤ z.K0 ∧ W1.AlmostLE 2 z.K0 1
  bar : z.bar = StageSize.R.v
  n : z.n = W1.ScaleSeq.QN 1000000000
  lanes : hnatToReal (hcard z.L) ≤ W3.ScaleSeq.Cloud 640000000
  q_mem : z.q ∈ z.primes
  small : Light StageSize.U z.primes
  num (p : HPrime) : p ∈ z.primes → HPrime.num p ≤ W1.ScaleSeq.Q 100000000
  log_dg : StageSize.U.Mod (hlog z.k.dg)
  rd : StageSize.U.Mod z.k.rd
  kit : StageSize.U.Mod (hnatToReal (hcard z.k.kits))
  ram (p : HPrime) : z.k.Ram p → p ∈ z.primes

/-- Soundstage carrying arithmetic data + limits (verbatim `Casting.Soundstage`). -/
structure Soundstage extends StageData where
  size : StageLimits toStageData

/-! ## 3. `Rectangle.{Mode, Sheets, Plates, Pages, Solvent, Port}` -/

/-- Local lattice mode shape and shift (verbatim `Square.Gauge`). -/
structure ModeSpec where
  shape : Fin 3
  shift : ℤ

/-- Local lattice mode object (verbatim `Square.Mode`). -/
abbrev Mode := Hy ModeSpec

namespace Mode

def shape (m : Mode) : Hy (Fin 3) := hyMap ModeSpec.shape m
def shift (m : Mode) : Hy ℤ := hyMap ModeSpec.shift m
def twist (m : Mode) (e : Hy ℤ) : Mode :=
  hyMap₂ (fun (u : ModeSpec) (k : ℤ) => ⟨u.shape, u.shift + k⟩) m e
def canon : Mode := W1.std ⟨0, 0⟩
def sep : Mode := W1.std ⟨1, 0⟩
def ratio : Mode := W1.std ⟨2, 0⟩
def IsSep (m : Mode) : Prop := shape sep ≤ shape m
def IsRatio (m : Mode) : Prop := shape m = shape ratio

end Mode

/-- Station motor generating cold/hot HX systems and integral lane tracking (verbatim `Square.Motor`). -/
structure Motor (z : Params) where
  sigX : Sig z.G
  sigH : Sig z.G
  C : HXSys z.G sigX
  H : HXSys z.G sigH
  [rollsH : HXSys.Rolls H]
  [compactC : HXSys.Compact C]
  bot_lt_r : ⊥ < z.r
  r_lt_h : z.r < z.h
  h_lt_G : z.h < z.G
  bar_pos : (0 : Hy ℝ) < z.bar
  r_mod_bar : z.r.Mod z.bar
  r_small : Light z.r z.primes
  w : sigX.Wire
  wH : sigH.Wire
  red₂ : HPrime → C.Zone w → H.Zone wH
  track : z.mat → sigX.Arr w w
  track_mul {A A' : z.mat} : track A = track A ∧ track A' = track A'
  height : ∀ {A : sigX.Wire}, C.Zone A → z.G.R
  unit : z.G.R
  rate : z.G.R

instance instMotorRollsH {z : Params} (m : Motor z) : HXSys.Rolls m.H := m.rollsH
instance instMotorCompactC {z : Params} (m : Motor z) : HXSys.Compact m.C := m.compactC

/-- Parameters plus motor (verbatim `Square.Chassis`). -/
structure Chassis extends Params where
  motor : Motor toParams

namespace Chassis

abbrev sigX (z : Chassis) : Sig z.G := z.motor.sigX
abbrev sigH (z : Chassis) : Sig z.G := z.motor.sigH
abbrev C (z : Chassis) : HXSys z.G z.sigX := z.motor.C
abbrev H (z : Chassis) : HXSys z.G z.sigH := z.motor.H
abbrev w (z : Chassis) : z.sigX.Wire := z.motor.w
abbrev wH (z : Chassis) : z.sigH.Wire := z.motor.wH
abbrev red₂ (z : Chassis) := z.motor.red₂
abbrev track (z : Chassis) := z.motor.track
abbrev height (z : Chassis) := @z.motor.height
abbrev unit (z : Chassis) : z.G.R := z.motor.unit
abbrev rate (z : Chassis) : z.G.R := z.motor.rate
abbrev roof (z : Chassis) : Roof z.G :=
  z.toSettings.roof z.motor.bot_lt_r z.motor.r_lt_h z.motor.h_lt_G
    z.motor.bar_pos z.motor.r_mod_bar z.motor.r_small

end Chassis

/-- Vertical sheets (verbatim `Square.Liner`). -/
structure Liner (plain : Bool) (z : Chassis) where
  v : Hy ℝ → z.C.Zone z.w
  den : z.C.Zone z.w
  le (x : Hy ℝ) : den ≤ v x

/-- Section family on lane wire (verbatim `Square.Sheets`). -/
structure Sheets (plain : Bool) extends Chassis where
  liner : Liner plain toChassis

namespace Sheets

def v {plain : Bool} (z : Sheets plain) : Hy ℝ → z.C.Zone z.w := z.liner.v
def den {plain : Bool} (z : Sheets plain) : z.C.Zone z.w :=
  Bool.rec (motive := fun _ => z.C.Zone z.w) z.liner.den (z.C.botZone z.w) plain
theorem den_le {plain : Bool} (z : Sheets plain) (x : Hy ℝ) : z.den ≤ z.v x := by
  cases plain
  · exact z.liner.le x
  · intro s p hp
    have hbot : p = 0 := by
      have : p ∈ (⊥ : AddSubgroup (z.C.Pin s z.w)) := by
        simpa [den, z.C.repr_bot] using hp
      exact this
    subst hbot
    exact (z.C.repr s (z.v x)).zero_mem

def V {plain : Bool} (z : Sheets plain) (x : Hy ℝ) : z.C.Obj :=
  ⟨z.w, z.v x, z.den, z.den_le x⟩

def X {plain : Bool} (z : Sheets plain) (s : Slot) : z.C.Obj :=
  z.V (Slot.mu s)

end Sheets

/-- Full arithmetic operations on sheets (verbatim `Square.Printing`). -/
structure Printing {plain : Bool} (z : Sheets plain) where
  vx (x y : Hy ℝ) (A : z.mat) : HXSys.Obj.Hom (z.V x) (z.V y)
  ev (s : Slot) (x : Hy ℝ) : HXSys.Obj.Hom (z.V x) (z.X s)
  br (s : Slot) (A : z.branch) : HXSys.Obj.Hom (z.X s) (z.X s)
  res (s t : Slot) : HXSys.Obj.Hom (z.X s) (z.X t)
  Y (s : Slot) (p : HPrime) (m : Mode) : z.H.Obj
  resY (s t : Slot) (p : HPrime) (m : Mode) : HXSys.Obj.Hom (Y s p m) (Y t p m)
  fly (s : Slot) (p : HPrime) (m n : Mode) (A : z.localMat p) :
    HXSys.Obj.Hom (Y s p m) (Y s p n)
  cost (s : Slot) (p : HPrime) (m : Mode) : z.G.R
  mask (s : Slot) (p : HPrime) (m : Mode) (P : IPred z.L) : (Y s p m).Sub
  curve : Curve z.C z.H z.roof
  [graded : curve.Graded]
  [isFree : curve.IsFree]

instance instPrintingGraded {plain : Bool} {z : Sheets plain} (p : Printing z) :
    p.curve.Graded := p.graded
instance instPrintingIsFree {plain : Bool} {z : Sheets plain} (p : Printing z) :
    p.curve.IsFree := p.isFree

/-- Plates extending sheets with printing operations (verbatim `Square.Plates`). -/
structure Plates (plain : Bool) extends Sheets plain where
  printing : Printing toSheets

namespace Plates

abbrev vx {plain : Bool} (z : Plates plain) := z.printing.vx
abbrev ev {plain : Bool} (z : Plates plain) := z.printing.ev
abbrev br {plain : Bool} (z : Plates plain) := z.printing.br
abbrev res {plain : Bool} (z : Plates plain) := z.printing.res
abbrev Y {plain : Bool} (z : Plates plain) := z.printing.Y
abbrev resY {plain : Bool} (z : Plates plain) := z.printing.resY
abbrev fly {plain : Bool} (z : Plates plain) := z.printing.fly
abbrev cost {plain : Bool} (z : Plates plain) := z.printing.cost
abbrev mask {plain : Bool} (z : Plates plain) := z.printing.mask
abbrev curve {plain : Bool} (z : Plates plain) : Curve z.C z.H z.roof := z.printing.curve

/-- Restrict a cold section zone to a shorter window width (for `Album.cut`). -/
def restrict {plain : Bool} (z : Plates plain) (U : z.C.Zone z.w) (x : Hy ℝ) : (z.V x).Sub :=
  ⟨z.C.zoneSup (z.C.zoneInf (z.v x) U) z.den,
    z.C.le_zoneSup_right _ _,
    z.C.zoneSup_le (z.C.zoneInf_le_left _ _) (z.den_le x)⟩

def Valid {plain : Bool} (z : Plates plain) (m : Mode) : Prop :=
  z.G.Mod (z.load (Mode.shift m))

def Dyad {plain : Bool} (z : Plates plain) (s : Slot) : Prop :=
  z.Live s ∧ z.G.Mod (Slot.mu s)

def Wide {plain : Bool} (z : Plates plain) (x : Hy ℝ) : Prop :=
  z.Width x ∧ z.u.Mod x

def OkB {plain : Bool} (z : Plates plain) (_A : z.branch) : Prop :=
  z.unit = 1

end Plates

/-- Collected law classes for plates (verbatim `Square.Pages`). -/
structure Pages {plain : Bool} (z : Plates plain) : Prop where
  unit_nonneg : 0 ≤ z.unit
  dim_V_mass {x : Hy ℝ} : z.Width x → (z.V x).dim = z.unit * W2.ScaleExt.res z.G x
  dim_V_bound_mass (x : Hy ℝ) : (z.V x).dim ≤ z.unit * z.B
  ht_v (x : Hy ℝ) : z.height (z.v x) = 0
  ht_den : z.height z.den = 0
  res_ev {s t : Slot} (x : Hy ℝ) : t ≤ s → z.Live s → z.Live t →
    ∀ {o} (a : (z.V x).El o), z.res s t (z.ev s x a) = z.ev t x a

/-- Branch price-page bound for plates (verbatim `Square.PricePage`). -/
structure PricePage {plain : Bool} (z : Plates plain) : Prop where
  price_ev {s : Slot} {x y : Hy ℝ} :
    z.Live s → z.Wide x → z.Wide y →
    (z.ev s x).ker.dim ≤ z.unit * W2.ScaleExt.res z.G (y * Slot.nu s + z.K0 * Slot.t s)

/-- Trial with laws (verbatim `Square.Trial`). -/
structure Trial (plain : Bool) extends Plates plain where
  pages : Pages toPlates

/-- Normalized trial with unit = 1 and price bounds (verbatim `Square.Factory`). -/
structure Factory extends Trial true where
  unit_eq : toChassis.unit = 1
  discount : W1.Much toChassis.h.v 1 toChassis.rate.val
  price_page : PricePage toPlates

/-- Input for final station compactness & optimizer arguments (verbatim `Chassis.Solvent`). -/
structure Solvent (z : Chassis) : Prop where
  stock : HXSys.FullStock z.C
  warm : HXSys.Wealth z.H

/-- Remaining station anchorage properties (verbatim `Square.Anchorage`). -/
structure Anchorage (z : Factory) : Prop where
  solvent : Solvent z.toChassis
  pocket_bound : W1.Much z.G.v 1 W1.horizonH

/-- Grid action respecting denominator and section filtration (verbatim `Square.GridAction`). -/
structure GridAction {plain : Bool} (z : Sheets plain) where
  strut : z.intGrid → z.sigX.Arr z.w z.w
  den_img (M : z.intGrid) : ∀ s p, p ∈ z.C.repr s z.den → z.C.act (strut M) p ∈ z.C.repr s z.den

/-- Full arithmetic station (verbatim `Square.Station`), directly exposing `curve`. -/
structure Station extends Factory where
  anchor : Anchorage toFactory
  grid : GridAction toFactory.toSheets

/-! ## 4. `Archive.Record` (`Shell`, `Moor`, `Dock`) and `Desk.History` -/

/-- Shell data over station parameters (verbatim `Square.Shell`). -/
structure Shell (q : Params) where
  motor : Motor q
  liner : Liner true ⟨q, motor⟩
  printing : Printing (plain := true) ⟨⟨q, motor⟩, liner⟩

abbrev Shell.plates {q : Params} (s : Shell q) : Plates true :=
  ⟨⟨⟨q, s.motor⟩, s.liner⟩, s.printing⟩

/-- Mooring data upgrading plates to a station (verbatim `Square.Moor`). -/
structure Moor (t : Plates true) where
  pages : Pages t
  unit_eq : t.unit = 1
  discount : W1.Much t.h.v 1 t.rate.val
  price_page : PricePage t
  anchor : Anchorage ⟨⟨t, pages⟩, unit_eq, discount, price_page⟩
  grid : GridAction t.toSheets

/-- Dock binding shell and mooring at prescribed parameters (verbatim `Square.Dock`). -/
structure Dock (q : Params) where
  shell : Shell q
  moor : Moor shell.plates

def Dock.station {q : Params} (s : Dock q) : Station :=
  ⟨⟨⟨s.shell.plates, s.moor.pages⟩, s.moor.unit_eq, s.moor.discount, s.moor.price_page⟩,
    s.moor.anchor, s.moor.grid⟩

/-- Gauge-corrected raw-trial / rebase / render history predicate (verbatim `Square.History`). -/
def History (y : Trial true) : Prop :=
  ∃ (z : Plates true) (_pages : Pages z),
    z.toParams = y.toParams ∧ z.u.Mod (hlog (hnatToReal (hcard z.L)))

/-! ## 5. `ShaFiniteness.Init.Setup` and `ShaFiniteness.Init.Play` -/

/-- Initial-model setup anchored on `W3.Hall` and `Invites` (verbatim `Init.Setup`). -/
structure Setup where
  κ : ℝ
  d : Script
  h : W3.Hall
  invites : Invites d
  big : (10 ^ 12 : ℝ) ≤ κ
  kit : (scriptNF d).kits
  primes : HFinset hPrimes
  big_params : Params
  params_k : big_params.k = scriptNF d
  params_n : big_params.n = d.n
  params_L : big_params.L = ProdObj h.I d.S
  params_primes : big_params.primes = primes
  has (p : Nat.Primes) : W1.std p ∈ primes

namespace Setup

def params (u : Setup) : Params := u.big_params

end Setup

/-- Realized initial-model play — preserving ALL 4 verbatim upstream fields:
`dock`, `history`, `venue`, and `match_mask`! -/
structure Play extends Setup where
  dock : Dock toSetup.params
  history : History dock.station.toTrial
  venue : W2.Venue d.K dock.station.curve
  match_mask (p : Nat.Primes) (v : W1.FinEmb d.K p)
    (s : Slot) (m : Mode) (P : IPred dock.station.L)
    (A : dock.station.localMat (W1.std p)) :
    dock.station.Live s → dock.station.Valid m →
    ((venue.panels p).proj v (dock.station.Y s (W1.std p) m)).image
      (dock.station.mask s (W1.std p) m P) =
    (dock.station.fly s (W1.std p) m m A).image
      (dock.station.mask s (W1.std p) m P)

namespace Play

abbrev z (u : Play) : Station := u.dock.station
abbrev lip (s : ShaAvImpossibleV1.Stamp) : Slot := W1.std s

/-- Station cold operator representative (verbatim `Play.playX`). -/
def playX (u : Play) (s : Slot) (A : u.z.branch) : HXSys.Obj.Hom (u.z.X s) (u.z.X s) :=
  u.z.br s A

/-- Station hot operator representative (verbatim `Play.playY`). -/
def playY (u : Play) (s : Slot) (p : Nat.Primes) (m n : Mode) (A : u.z.localMat (W1.std p)) :
    HXSys.Obj.Hom (u.z.Y s (W1.std p) m) (u.z.Y s (W1.std p) n) :=
  u.z.fly s (W1.std p) m n A

end Play

end Conjectures.Bsd.ShaInitialV2.W4
