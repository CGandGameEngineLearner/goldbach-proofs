import Conjectures.Bsd.ClosureShaAvInitialL2V1.M06FluxAndDesk

/-!
Pure-germ Layer-2 Square, Initial, Venue, Play, Album, Roster, and Plans signatures
mirroring:
  - OAI.NumberTheory.RankCircuits.Square.{Roof, Fields, Kit, Station, Curve, WC.Base}
  - OAI.NumberTheory.ShaFiniteness.Initial.{Invite, Hall, Setup, Venue, Play, Cart.Price, Plans}
  - OAI.NumberTheory.EllipticRank.Desk.{Album, History}
  - OAI.NumberTheory.ShaFiniteness.Initial.Seating.Roster

Directly reuses Conjectures.Bsd.ShaAvCoarseV1.{Cp, Arch, Place}
and Conjectures.Bsd.ShaAvArenaV2.{Script, Gate} with zero shadow structs.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialL2V1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Square

/-- Prime-indexed parameter roof on a finest HX scale G. -/
structure Roof (G : Scale) where
  h : Scale
  r : Scale
  bar : HR
  bar_pos : 0 < bar
  bar_mod : r.Mod bar
  primes : HFinset (fixed Nat.Primes)
  pays : HFinset (fixed Nat.Primes)
  only : HFinset.Subset pays primes

/-- Bundled Galois number field for station interfaces. -/
structure StationField where
  K : Type
  field : Field K
  nf : NumberField K
  gal : IsGalois ℚ K

/-- Integral-coordinate basis chart over all archimedean embeddings. -/
structure Kit (K : Type) [Field K] [NumberField K] where
  cost : ℝ
  nonneg : 0 ≤ cost

/-- Stage sizing constants matching Ambient.Budget.StageSize. -/
def stageBar : HR := (QS 300000000).v

/-- Underlying arithmetic data for a soundstage. -/
structure StageData where
  F : StationField
  K0 : HR
  n : HN
  bar : HR
  L : Obj.{0}
  primes : HFinset (fixed Nat.Primes)
  q : Nat.Primes

/-- Compatibility limits for a soundstage. -/
structure StageLimits (z : StageData) : Prop where
  big_K0 : (10 ^ 12 : HR) ≤ z.K0
  bar_pos : 0 < z.bar
  q_mem : HFinset.mem (std z.q) z.primes

/-- Soundstage bundling arithmetic data and verified limits. -/
structure Soundstage where
  data : StageData
  limits : StageLimits data

/-- Work curve relating a cold HX category C and a hot HX category H along roof t. -/
structure Curve {G : Scale} {kC kH : HX.Sig G}
    (C : HX G kC) (H : HX G kH) (t : Roof G) where
  Bundle : C.Obj → (Nat.Primes → H.Obj) → Type 1
  mark : ∀ {X X'}, Bundle X X' → X.Sub → G.R
  red : ∀ {X X'}, Bundle X X' → Nat.Primes → X.Sub → (X' (⟨2, Nat.prime_two⟩)).Sub

/-- Finite-row branch pricing sheet (Cart.Price). -/
structure Plates (plain : Bool) where
  G : Scale
  sharp : Scale
  kC : HX.Sig G
  C : HX G kC
  w : kC.Wire
  Slot : Type
  branch : Type
  X : Slot → C.Obj
  V : HR → C.Obj
  br : ∀ s, branch → HX.Obj.Hom (X s) (X s)
  ev : ∀ s x, HX.Obj.Hom (V x) (X s)
  height : ∀ {A : kC.Wire}, C.Zone A → G.R
  K0 : HR
  Live : Slot → Prop
  Wide : HR → Prop
  Dyad : Slot → Prop
  OkB : branch → Prop
  htB : branch → G.R

/-- Rectangular branch price requirement (exact mirror of Square.PriceN). -/
def PriceN (z : Plates true) (n : ℕ) : Prop :=
  ∀ (s : z.Slot) (x y : HR) (A : Fin (n + 1) → z.branch),
    z.Live s → z.Wide x → z.Wide y → z.Dyad s →
    (∀ i, z.OkB (A i)) → (∀ i, z.htB (A i) ≤ 0) →
    (z.height (z.X s).den).val ≤ y + z.K0

/-- Station realized on a soundstage with work curve and plates. -/
structure Station where
  stage : Soundstage
  G : Scale
  kC : HX.Sig G
  kH : HX.Sig G
  C : HX G kC
  H : HX G kH
  roof : Roof G
  curve : Curve C H roof
  toPlates : Plates true
  grid : toPlates.C.Zone toPlates.w
  Seated : Prop

/-- Dock attaching a station to a soundstage. -/
structure Dock (s : Soundstage) where
  station : Station
  stage_eq : station.stage = s

/-- Certificate on the unit tape with visible full-tape extensions (Desk.Album). -/
structure Album (z : Station) (p : XTR.Concert) where
  book : p.Book (z.toPlates.V 1)
  side : XTR.Temp p.I → XTR.Lane p.I XTR.lanes → HR → z.toPlates.C.Zone (z.toPlates.V 1).wire
  cut_eq : ∀ v l a, side v l a = ((book.flag v l).cut a).zone

end Square

namespace Init

/-- Lane index multiplexing the gate action (Initial.Hall). -/
structure Hall where
  I : Obj.{0}
  idx : HIdx I
  ne : Nonempty I
  bound : hnatToReal (hcard I) ≤ Q 100000000
  move : Gate → HPerm I

/-- Parameter conditions on an arithmetic script (Initial.Invite). -/
structure Invites (K : Type) [Field K] [NumberField K] (n : HN) (S : Obj.{0}) : Prop where
  complex : ∃ i : K, i ^ 2 = -1
  precision : n = QN 1000000000
  spectators : hnatToReal (hcard S) ≤ Cloud 650000000

/-- Choices producing a soundstage (Initial.Setup). -/
structure Setup where
  κ : ℝ
  F : Square.StationField
  n : HN
  S : Obj.{0}
  h : Hall
  invites : @Invites F.K F.field F.nf n S
  big : (10 ^ 12 : ℝ) ≤ κ
  primes : HFinset (fixed Nat.Primes)
  limits : Square.StageLimits {
    F := F
    K0 := std κ
    n := n
    bar := Square.stageBar
    L := ProdObj h.I S
    primes := primes
    q := ⟨2, Nat.prime_two⟩
  }
  has : ∀ p : Nat.Primes, HFinset.mem (std p) primes

def Setup.stage (u : Setup) : Square.Soundstage where
  data := {
    F := u.F
    K0 := std u.κ
    n := u.n
    bar := Square.stageBar
    L := ProdObj u.h.I u.S
    primes := u.primes
    q := ⟨2, Nat.prime_two⟩
  }
  limits := u.limits

/-- Central embedding splitting of the horizontal hot category (Initial.Venue.Panels). -/
structure Panels {G : Scale} {kH : HX.Sig G} (H : HX G kH) (I : Type) where
  proj : I → ∀ X : H.Obj, HX.Obj.End X
  idem : ∀ i X, HX.Obj.Hom.comp (proj i X) (proj i X) = proj i X

/-- Venue realizing a finite-embedding splitting on a work curve (Initial.Venue). -/
structure Venue (K : Type) [Field K] [NumberField K]
    {G : Scale} {kC kH : HX.Sig G} {C : HX G kC} {H : HX G kH} {t : Square.Roof G}
    (W : Square.Curve C H t) where
  has : ∀ p : Nat.Primes, HFinset.mem (std p) t.primes
  panels : ∀ p : Nat.Primes, Panels H (FinEmb K p)

/-- Realized play carrying dock, venue, and mask agreement (Initial.Play). -/
structure Play extends Setup where
  dock : Square.Dock toSetup.stage
  venue : @Venue toSetup.F.K toSetup.F.field toSetup.F.nf
    dock.station.G dock.station.kC dock.station.kH dock.station.C dock.station.H
    dock.station.roof dock.station.curve

def Play.z (u : Play) : Square.Station := u.dock.station

/-- Finite-row strengthened branch pricing (Initial.Plans.Play.Paid). -/
def Play.Paid (u : Play) : Prop := ∀ n : ℕ, Square.PriceN u.z.toPlates n

/-- Second conjunct of Init.produce (OAI.NumberTheory.ShaFiniteness.Init.Plans). -/
def Plans : Prop :=
  ∃ κ : ℝ, (10 ^ 12 : ℝ) ≤ κ ∧ ∀ (u : Setup), u.κ = κ → ∀ (p : XTR.Concert),
    ∃ x : Play, x.toSetup = u ∧ x.Paid ∧ Nonempty (Square.Album x.z p)

end Init

namespace Casting

/-- Seated delivery roster (OAI.NumberTheory.EllipticRank.Casting.Roster). -/
def Roster : Prop :=
  ∃ K0 : ℝ, (10 ^ 12 : ℝ) ≤ K0 ∧ ∀ s : Square.Soundstage,
    s.data.K0 = std K0 →
    (letI := s.data.F.field; ∃ i : s.data.F.K, i ^ 2 = -1) →
    ∃ d : Square.Dock s, d.station.Seated

end Casting

end Conjectures.Bsd.ShaAvInitialL2V1
