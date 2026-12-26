import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W4Play
import Conjectures.Bsd.ClosureShaInitialV2.W5OpAndGaugeAnchors
import Conjectures.Bsd.ClosureShaInitialV2.W5Represent

/-!
p619 Wave W5 — Verbatim Field-Preserving `OAI` Top-Level `Init.{GaugeSlip,GaugeBook,Plans}`
and `WearTheory` Closure:
- `GaugeSlip` (cold/can/sep links, `base_can`, `base_sep`, `changeY`, `red`, `playX`, `playY`)
- `GaugeBook` (`slip`, `res`)
- `cabinetOrdinary`, `cabinetExtra`, `cabinetFee` (ordinary + probe fees!)
- `ThinBound` & **`class WearTheory : Prop`** (verbatim `OAI.NumberTheory.ShaFiniteness.Init.WearTheory`)
- `SaleRow` (`Initial.Cart.Tuple`: `cord`, `zips`, `tuple`, `cut`)
- `PriceN` & `Play.Paid` (`Initial.Cart.Price`, `Initial.Plans`)
- `Album` (`EllipticRank.Desk.Album` over `W3.XTR.Concert`, using `z.restrict`)
- **`Plans`** (verbatim `OAI.NumberTheory.ShaFiniteness.Init.Plans`)

Defeq-anchored directly onto `W2.RCPortal`, `W3.XTR.Concert`, `W4.Play`,
`W5.Opening`, and `ClosureShaAvImpossibleV1.{Square,BAction,Fee,Menu,Stamp,Room}`.
Zero `p283` reuse; zero `ClosureShaAvImpossibleV1.ShowTheory` use; zero tautological stubs.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W5

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.W2 (RCPortal)
open Conjectures.Bsd.ShaInitialV2.W2.HX (HXSys)
open Conjectures.Bsd.ShaInitialV2.W3
open Conjectures.Bsd.ShaInitialV2.W4 (Setup Play Mode Station Plates)

/-! ## 1. `Initial.GaugeSlip` & `Initial.GaugeBook` (verbatim fields) -/

/-- Station trace on one slot, independent of coats (verbatim `Init.GaugeSlip`). -/
structure GaugeSlip {u : Play} {W : WC (scriptWt u.d)} (P : RCPortal u.venue W)
    (s : Stamp) (F : W.Face) (enf : F.Bases) (action : BAction u.d F.obj)
    (act : ∀ v : FinPlace u.d.K, u.d.Bop → Tower.Hom (F.loc v) (F.loc v)) where
  cold : P.cold.Link (u.z.X (Play.lip s)) F.obj
  can (v : FinPlace u.d.K) :
    (P.hot v).Link (u.z.Y (Play.lip s) (W1.std v.1) Mode.canon) (F.loc v)
  sep (v : FinPlace u.d.K) :
    (P.hot v).Link (u.z.Y (Play.lip s) (W1.std v.1) Mode.sep) (F.loc v)
  base_can (v : FinPlace u.d.K) : (can v).base = F.base v
  base_sep (v : FinPlace u.d.K) : (sep v).base = enf v
  changeY (v : FinPlace u.d.K)
    (f : HXSys.Obj.Hom (u.z.Y (Play.lip s) (W1.std v.1) Mode.canon)
                       (u.z.Y (Play.lip s) (W1.std v.1) Mode.sep)) :
    (can v).map (sep v) f = (F.loc v).id
  red (v : FinPlace u.d.K) (U : (u.z.X (Play.lip s)).Sub)
    (paintU : (u.z.Y (Play.lip s) (W1.std v.1) Mode.sep).Sub) :
    (sep v).Models paintU (F.red v (cold.cut U))
  playX (T : u.d.Bop) (repT : u.z.branch) :
    cold.map cold (u.playX (Play.lip s) repT) = action.act T
  playY (T : u.d.Bop) (repT : ∀ v : FinPlace u.d.K, u.z.localMat (W1.std v.1))
    (v : FinPlace u.d.K) :
    (sep v).map (sep v) (u.playY (Play.lip s) v.1 Mode.sep Mode.sep (repT v)) = act v T

/-- Opening comparison interface (verbatim `Init.GaugeBook`). -/
structure GaugeBook (u : Play) (S : ShaAvImpossibleV1.Square u.d)
    (P : RCPortal u.venue S.W) where
  slip (s : S.menu) :
    GaugeSlip P s.val (S.slot s).toFace (S.slot s).enf (S.slot s).toBAction (S.slot s).hot
  res {s t : S.menu} (h : t.val.Thin s.val)
    (f : HXSys.Obj.Hom (u.z.X (Play.lip s.val)) (u.z.X (Play.lip t.val))) :
    (slip s).cold.map (slip t).cold f = S.res s t

/-! ## 2. `ThinBound` & `WearTheory` (verbatim `Init.WearTheory` on `ShaAvImpossibleV1.Cabinet.{ordinary,fee}`) -/

/-- Uniform ordinary bounds including all thinner orders (verbatim `Square.ThinBound`). -/
def ThinBound {D : Script} (S : ShaAvImpossibleV1.Square D) (C : ℝ) : Prop :=
  ∀ {s : Stamp}, CoreStamp s → ∀ t : S.menu, t.val.Thin s → S.toCabinet.ordinary t ≤ C * s.t

/-- Verbatim `OAI.NumberTheory.ShaFiniteness.Init.WearTheory` using exact `S.toCabinet.fee`! -/
class WearTheory : Prop where
  opening (u : Play) (S : ShaAvImpossibleV1.Square u.d) (P : RCPortal u.venue S.W) :
    Room u.d.S u.d.n → S.menu = ⊤ → GaugeBook u S P →
    ∀ {C : ℝ}, 0 ≤ C → ThinBound S C →
    Opening (2 * C + 32) u.d S.toCabinet.fee

/-! ## 3. `Initial.Cart.Tuple` (`SaleRow`) & `Initial.Cart.Price` (`PriceN`) -/

namespace SaleRow

variable {G : W1.Scale} {κ : W2.HX.Sig G} {C : HXSys G κ}

/-- Tuples of arity `n + 1` (verbatim `SaleRow.cord`). -/
def cord (w : κ.Wire) : ℕ → κ.Wire
  | 0 => w
  | n + 1 => W2.HX.Knobs.prod w (cord w n)

/-- Product zone of arity `n + 1` (verbatim `SaleRow.zips`). -/
def zips {w : κ.Wire} (U : C.Zone w) : ∀ n : ℕ, C.Zone (cord w n)
  | 0 => U
  | n + 1 => C.prodZone U (zips U n)

theorem zips_mono {w : κ.Wire} {U V : C.Zone w} (h : U ≤ V) :
    ∀ n : ℕ, zips U n ≤ zips V n
  | 0 => h
  | n + 1 => fun s z hz => by
      have hz' := (C.repr_prod U (zips U n) (z : C.Pin s (W2.HX.Knobs.prod w (cord w n)))).mp hz
      exact (C.repr_prod V (zips V n) (z : C.Pin s (W2.HX.Knobs.prod w (cord w n)))).mpr
        ⟨h s hz'.1, zips_mono h n s hz'.2⟩

/-- Tuple HX object of arity `n + 1` (verbatim `SaleRow.tuple`). -/
def tuple (n : ℕ) (X : C.Obj) : C.Obj where
  wire := cord X.wire n
  num := zips X.num n
  den := zips X.den n
  le := zips_mono X.le n

/-- Tuple subspace cut of arity `n + 1` (verbatim `SaleRow.cut`). -/
def cut (n : ℕ) {X : C.Obj} (U : X.Sub) : (tuple n X).Sub where
  zone := zips U.zone n
  lo := zips_mono U.lo n
  hi := zips_mono U.hi n

end SaleRow

/-- Rectangular branch price requirement of standard arity `n + 1` (verbatim `Square.PriceN`). -/
def PriceN (z : Plates true) (n : ℕ) : Prop :=
  ∀ (s : W4.Slot) (x y : Hy ℝ) (A : Fin (n + 1) → z.branch),
    z.toParams.Live s → z.Dyad s → z.Wide x → z.Wide y →
    (∀ i, z.OkB (A i)) →
    ∀ U : (SaleRow.tuple n (z.V x)).Sub,
      z.height U.zone ≤ W2.ScaleExt.res z.G (y * W4.Slot.nu s + z.K0 * W4.Slot.t s)

/-- Finite-row strengthened branch pricing (verbatim `Init.Play.Paid`). -/
def Play.Paid (u : Play) : Prop := ∀ n : ℕ, PriceN u.z.toPlates n

/-! ## 4. `EllipticRank.Desk.Album` & `Initial.Plans` (verbatim over `W3.XTR.Concert`) -/

/-- Certificate on the unit tape over `W3.XTR.Concert` (verbatim `Square.Album`). -/
structure Album (z : Station) (p : XTR.Concert) where
  book : p.Book (z.V 1)
  side : XTR.Temp p.I → XTR.Lane p.I W3.XTR.lanes → Hy ℝ → z.C.Zone z.w
  cut (v : XTR.Temp p.I) (l : XTR.Lane p.I W3.XTR.lanes) (a : Hy ℝ) :
    z.restrict (side v l a) 1 = (book.flag v l).cut a

/-- Universal play-production proposition (verbatim `Init.Plans`). -/
def Plans : Prop :=
  ∃ κ : ℝ, (10 ^ 12 : ℝ) ≤ κ ∧ ∀ (u : Setup), u.κ = κ → ∀ (p : XTR.Concert),
    ∃ x : Play, x.toSetup = u ∧ Play.Paid x ∧ Nonempty (Album x.z p)

end Conjectures.Bsd.ShaInitialV2.W5
