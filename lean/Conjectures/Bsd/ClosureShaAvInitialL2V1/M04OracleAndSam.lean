import Conjectures.Bsd.ClosureShaAvInitialL2V1.M03HxPlate

/-!
Pure-germ Layer-2 Oracle and SAM signatures mirroring:
  - OAI.NumberTheory.RankCircuits.NSA.Oracle (Oracle.Spec, Ready)
  - OAI.NumberTheory.EllipticRank.SAM.{Clock, Port, Rig, Spec, Sampling}

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialL2V1

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel

namespace Oracle

/-- Fixed large ticket alphabet matching upstream NSA.Oracle.Ticket. -/
structure Ticket where
  code : Alphabet 32

abbrev World := Finset Ticket
abbrev Reader := World → ℝ
abbrev Form := Reader →ₗ[ℝ] ℝ

/-- Probability functional supported on P. -/
structure Supports (σ : Form) (P : World → Prop) : Prop where
  const : ∀ x : ℝ, σ (fun _ => x) = x
  positive : ∀ (f : Reader) (B : ℝ),
    (∀ w, |f w| ≤ B) → (∀ w, P w → 0 ≤ f w) → 0 ≤ σ f

/-- Oracle scale parameters derived transparently from horizonH. -/
def width : HR := hexp (hexp ((17 / 16 : HR) * hlog (hlog horizonH)))

def precision : HR :=
  let l := hlog (hlog horizonH)
  max 2 (hexp (l / hlog (hlog l)))

def ceiling : HR := hexp precision

abbrev Worlds := fixed World
abbrev Read := Worlds → HR
abbrev Menu := Read → Prop

/-- Horizon-polynomial cardinality bound on a hyperfinite set. -/
def Fits (card : HN) : Prop := Grow horizonH (hnatToReal card) 1

/-- Optimization interval box. -/
def Box (x : HR) : Prop := 1 < precision - x ∧ precision - x < ceiling

/-- Preference up to inverse-precision-squared tolerance. -/
def Wins (x y : HR) : Prop :=
  precision - x ≤ (1 + 1 / precision ^ 2) * (precision - y)

/-- Weak local observer. -/
structure Observer (full : Prop) where
  eval : Read → HR
  realize : ∀ (s : Set Reader) (t : Finset Ticket),
    s.Finite → t.card < Nat.succ t.card →
    ∃ σ : Form,
      Supports σ (fun _ => True) ∧
      (full → Supports σ (fun w => t ⊆ w))

/-- Anchor filter on observers agreeing on a finite reading family. -/
def around {full : Prop} (ω : Observer full) (p : Observer full → Prop) : Prop :=
  ∃ s : Set Read, s.Finite ∧
    ∀ t : Observer full, (∀ f ∈ s, t.eval f = ω.eval f) → p t

/-- Optimization spec for a single observer over all robustly bounded menus. -/
structure Spec {full : Prop} (ω : Observer full) : Prop where
  opt : ∀ (s : Set Menu), s.Finite →
    around ω (fun t => ∀ m ∈ s, (∃ f, m f) ∧ ∀ f, m f → Box (t.eval f)) →
    ∃ p : Menu → Read, ∀ m ∈ s,
      m (p m) ∧ ∀ f, m f → Wins (ω.eval (p m)) (ω.eval f)

/-- Master oracle readiness (OAI.NumberTheory.RankCircuits.NSA.Oracle.Ready). -/
def Ready : Prop := ∃ ω : Observer True, Spec ω

end Oracle

namespace SAM

/-- Clock parameters in an HX category with summation scale G. -/
structure Clock (G : Scale) where
  L : HN
  g : HN
  g_inf : Much 1 1 (hnatToReal g)
  g_le : g ≤ L
  N_mod : G.Mod (hnatToReal (Scale.htwoPow (L * g ^ 3)))
  room : Scale.htwoPow ((Scale.htwoPow L) ^ 10) ≤ horizonN

namespace Clock

def q {G : Scale} (c : Clock G) : HN := Scale.htwoPow c.L
def S {G : Scale} (c : Clock G) : HN := Scale.htwoPow (c.L * c.g)
def M {G : Scale} (c : Clock G) : HN := Scale.htwoPow (c.L * c.g ^ 2)
def N {G : Scale} (c : Clock G) : HN := Scale.htwoPow (c.L * c.g ^ 3)
def t {G : Scale} (c : Clock G) : HN := c.L * c.g

/-- Summation room for binary gossip. -/
class Fast {G : Scale} (c : Clock G) : Prop where
  gossip : G.Mod (hnatToReal (Scale.htwoPow (c.t ^ 2)))

end Clock

/-- Pure-germ evaluation of an internal permutation on an element. -/
def hpermApply {I : Obj.{0}} (g : HPerm I) (x : I) : I := by
  classical
  let s := tokStage I
  let α := tokRep I
  have hI : I.token = GermKit.g s α := tok_eq I
  have hP : (HPerm I).token = GermKit.g s (fun k => Equiv (α k) (α k)) := by
    rw [HPerm, HEquiv, obj₂, Obj.token_ofToken, hI]; rfl
  let pg := GermKit.exists_pay ((tok_payload g).trans hP)
  let rg := pg.choose
  let gv := pg.choose_spec.choose
  let px := GermKit.exists_pay ((tok_payload x).trans (hI.trans (GermKit.g_reidx rg α).symm))
  let rx := px.choose
  let xv := px.choose_spec.choose
  let d := GermKit.pay rx.stage (fun k => gv (rx k) (xv k))
  have hd : GermKit.tok d = I.token := (GermKit.tok_pay rx.stage _).trans (by
    change GermKit.g rx.stage (fun k => α (rg (rx k))) = I.token
    rw [GermKit.g_reidx rx (fun k => α (rg k)), GermKit.g_reidx rg α, hI])
  exact fromPayload I d hd

/-- Internal permutation net: vertices I, seed J. -/
abbrev Net (I J : Obj.{0}) := J → HPerm I

/-- Variance upper-bound witness over a hyperfinite vertex set. -/
def varianceBound {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
    {I : Obj.{0}} (F : I → V.Flag) (v : HR) : Prop :=
  ∀ i i' : I, ((F i).dist (F i')).val ^ 2 ≤ v

/-- Edge energy upper-bound witness along a permutation net. -/
def edgeBound {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
    {I J : Obj.{0}} (p : Net I J) (F : I → V.Flag) (e : HR) : Prop :=
  ∀ (j : J) (i : I), ((F i).dist (F (hpermApply (p j) i))).val ^ 2 ≤ e

/-- Poincare inequality on flags up to negligible additive error. -/
def Expands {G : Scale} {kx : HX.Sig G} {C : HX G kx}
    (d : G.R) (V : C.Obj) {I J : Obj.{0}} (p : Net I J) : Prop :=
  ∀ (F : I → V.Flag), (∀ i, (F i).Within 0 1) →
    ∀ (e : HR), edgeBound p F e →
      ∃ v : HR, varianceBound F v ∧ AlmostLE d.val v (100 * e)

/-- Short-seeded expanding permutation net exists on V. -/
def Port {G : Scale} {kx : HX.Sig G} {C : HX G kx}
    (c : Clock G) (V : C.Obj) : Prop :=
  ∃ (I J : Obj.{0}) (_ : Testable I) (_ : Testable J)
    (_ : Nonempty I) (_ : Nonempty J)
    (h s : HN), (2 : HN) ^ 50 ≤ h ∧ h ≤ c.q ∧ (2 : HN) ^ 40 * s ≤ h ∧
      hcard I = Scale.htwoPow h ∧ hcard J = Scale.htwoPow s ∧
      ∃ p : Net I J, Expands (Scale.R.of (hnatToReal c.g)) V p

/-- Solving menu of tests over a clock and vertex object. -/
structure Menu (I D : Obj.{0}) (len : HN) where
  slots : HN
  slots_eq : slots = len
  pick : I → D → HR

/-- Predicate stating that a menu solves V at clock c with parameters P, eps. -/
def Menu.Solves {G : Scale} {kx : HX.Sig G} {C : HX G kx}
    {I D : Obj.{0}} {len : HN} (M : Menu I D len)
    (V : C.Obj) (c : Clock G) (P : HR) (eps : G.R) : Prop :=
  0 < P ∧ 0 < eps.val ∧ ∀ i : I, ∃ d : D, |M.pick i d| ≤ P + eps.val

/-- Sampling goal: Port supplies a solving menu. -/
def Sampling {G : Scale} {kx : HX.Sig G} {C : HX G kx}
    (c : Clock G) (V : C.Obj) : Prop :=
  c.Fast →
  Port c V → AlmostLE G.v V.dim.val 1 →
  ∀ (I D : Obj.{0}) [HFinite I] [HFinite D],
    (∃ s : HN, hcard I = Scale.htwoPow s) →
    (∃ s : HN, hcard D = Scale.htwoPow s) →
    Grow (hnatToReal c.q) (hnatToReal (hcard I)) 1 →
    Grow (hnatToReal c.q) (hnatToReal (hcard D)) 1 →
    ∀ (P : HR), 2 ≤ P → Grow (hnatToReal c.q) P 1 →
    ∀ (eps : G.R), 0 < eps.val → Grow (hnatToReal c.g) 1 eps.val →
    ∀ (a : ℕ), Scale.Small G (HFin (c.q ^ a)) →
    ∃ M : Menu I D (c.q ^ a), M.Solves V c P eps

/-- Universal sampling requirement consumed by Geo.relative. -/
def NeedsSampling : Prop :=
  ∀ {G : Scale} {kx : HX.Sig G} {C : HX G kx} (c : Clock G) (V : C.Obj),
    Sampling c V

end SAM

end Conjectures.Bsd.ShaAvInitialL2V1
