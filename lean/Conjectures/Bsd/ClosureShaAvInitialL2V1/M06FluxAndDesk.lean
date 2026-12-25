import Conjectures.Bsd.ClosureShaAvInitialL2V1.M05GeoAndXtr

/-!
Pure-germ Layer-2 Flux and Desk signatures mirroring:
  - OAI.NumberTheory.EllipticRank.Flux.{Template, Request, Target, Solver}
  - OAI.NumberTheory.EllipticRank.Desk.Score

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialL2V1

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.NSA

namespace FQ

/-- Input datum for the frequency-quotient Mill. -/
structure Input where
  G : Scale
  k : HX.Sig G
  base : HX G k

/-- Mill packaging an HX category over an FQ input. -/
structure Mill (z : Input) where
  C : HX z.G z.k
  root : C.Obj

/-- Request pool over an FQ input with prediction predicate. -/
structure Pool (z : Input) where
  count : HN
  Prediction : Mill z → Prop

/-- Regime hypothesis governing Flux answers. -/
class Regime (z : Input) : Prop where
  large_base : Scale.leScale (EjS 2) z.G

end FQ

namespace Flux

/-- Black-box XTR solver (OAI.NumberTheory.EllipticRank.Flux.Solver). -/
def Solver : Prop :=
  ∀ {G H : Scale} {kx : HX.Sig G} {k2 : HX.Sig H}
    {C : HX G kx} {E : HX H k2}
    {O : C.Obj} {P : XTR.Recipient E},
      XTR.NoPort O → XTR.Equipped O P → XTR.Output P

/-- Client template approximating an XTR output. -/
structure Template {G : Scale} {k : HX.Sig G} (C : HX G k) where
  N : Obj.{0}
  testable : Testable N
  emit : ∀ {V : C.Obj}, (N → V.Sub) → N → V.Sub
  penalty : ∀ {V : C.Obj}, (N → V.Sub) → G.R
  lift : ∀ (P : XTR.Recipient C), XTR.Output P →
    ∃ (V : C.Obj) (ok : V.Sub → Prop) (u : N → V.Sub),
      P V ok ∧ (∀ t, ok (emit u t)) ∧ penalty u ≤ 0

/-- Optimization request attached to a Mill. -/
structure Request {z : FQ.Input} (m : FQ.Mill z) where
  V : m.C.Obj
  total : m.C.Obj
  J : Type
  target : J → z.G.R
  price : J → total.Sub → z.G.R
  Good : HX.Obj.End V → Prop
  Sync : total.Sub → Prop
  Valid : FQ.Pool z → Prop

/-- Housing setup attached to a Flux request. -/
structure Request.Setup {z : FQ.Input} {m : FQ.Mill z} (a : Request m) where
  e : Housing.Env
  S : Housing.Stock e.d
  tolInv : HR
  veto : Geo.Veto tolInv e S
  action : Housing.Action e S a.V
  good_scalar : ∀ s : S.Scalar, a.Good (action.scalar s)
  good_gate : ∀ g : S.Table, a.Good (action.gate g)
  activate : ∀ g : S.Table, Housing.Ready e S tolInv⁻¹ g →
    Scale.Tiny z.G (action.gate g).ker.dim.val

/-- Synchronized low-price sector answering a Flux request for a template. -/
def Request.Answer {z : FQ.Input} [FQ.Regime z] {m : FQ.Mill z}
    (a : Request m) (t : Template m.C) : Prop :=
  ∃ (lo hi : a.total.Sub) (u : t.N → a.total.Sub),
    a.Sync lo ∧ a.Sync hi ∧
    (∀ j, (a.price j hi - a.price j lo).val ≤ 10 * (a.target j).val * a.total.dim.val) ∧
    (1 : z.G.R) ≤ a.total.dim ∧
    (∀ i, a.Sync (t.emit u i)) ∧
    (t.penalty u).val ≤ a.total.dim.val / 100

/-- Flux target theorem (OAI.NumberTheory.EllipticRank.Flux.Theorem). -/
def Theorem : Prop :=
  (∀ {z : FQ.Input} (m : FQ.Mill z) (r : FQ.Pool z), r.Prediction m) ∧
  ∀ {z : FQ.Input} [FQ.Regime z] {m : FQ.Mill z} (r : FQ.Pool z)
    (a : Request m), a.Valid r → a.Setup → ∀ t : Template m.C, a.Answer t

end Flux

namespace Desk

/-- Scale through which emitted cut lengths are transferred. -/
abbrev receipt : Scale := SlackS 600000000

/-- Nondecreasing transfer of cuts preserving meet lengths. -/
structure Forwards {G G' : Scale} {k : HX.Sig G} {k' : HX.Sig G'}
    {C : HX G k} {C' : HX G' k'} {V : C.Obj} {W : C'.Obj}
    {N : Type} (x : N → V.Sub) (y : N → W.Sub) : Prop where
  bot : ∀ {i}, x i = HX.Obj.Sub.bot V → y i = HX.Obj.Sub.bot W
  top : ∀ {i}, x i = HX.Obj.Sub.top V → y i = HX.Obj.Sub.top W
  mono : ∀ {i j}, HX.Obj.Sub.leSub (x i) (x j) → HX.Obj.Sub.leSub (y i) (y j)
  dim : ∀ i j,
    AlmostEq receipt.v
      (((HX.Obj.Sub.infSub (y i) (y j)).dim / W.dim).val)
      (((HX.Obj.Sub.infSub (x i) (x j)).dim / V.dim).val)

/-- Good templates furnish ray certificates on transferred spaces. -/
def Reads {G : Scale} {k : HX.Sig G} {C : HX G k}
    (p : XTR.Concert) (t : Flux.Template C) : Prop :=
  ∀ {V : C.Obj} (u : t.N → V.Sub), (1 : G.R) ≤ V.dim →
    (t.penalty u).val ≤ V.dim.val / 100 →
  ∀ {k' : HX.Sig receipt} {C' : HX receipt k'} {W : C'.Obj}
    (y : t.N → W.Sub), W.dim = 1 → Forwards (t.emit u) y →
    ∃ (book : p.Book W) (sel : XTR.Temp p.I → XTR.Lane p.I XTR.lanes → HR → t.N),
      ∀ v l a, y (sel v l a) = (book.flag v l).cut a

/-- XTR-side target (OAI.NumberTheory.EllipticRank.Desk.SheetMusic). -/
def SheetMusic : Prop :=
  ∀ {G : Scale}, Scale.leScale receipt G → ∀ {k : HX.Sig G} (C : HX G k)
    (p : XTR.Concert), ∃ t : Flux.Template C, Reads p t

end Desk

end Conjectures.Bsd.ShaAvInitialL2V1
