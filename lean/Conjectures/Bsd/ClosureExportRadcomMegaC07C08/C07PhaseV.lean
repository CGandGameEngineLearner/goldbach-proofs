import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.Horizontal
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.PacketExt

/-!
Positive expressions, cone geometry, looms, legal widths, trials cells,
vertical markers `VMark`, phase-equipped vertical markers `PhaseV`,
masks, calibration, and `PhaseV.{Axes,Primed,PrimedAll}`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C07/D/{Formula,Primed}.lean, C07/A/{Cell,Grid,Price,Syntax,Net,Rect,Loom/Defs,Loom/Packet,Single/Defs}.lean,
C07/B/{Const,Legal}.lean, C07/B/VMark/{Defs,Joint,Cuts,Phase,Mask,Valid,Calibration}.lean,
C07/E/Trials/Cell.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter Set MeasureTheory
open scoped BigOperators Quaternion RealInnerProductSpace Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC06Faithful

/-! ## 1. Positive lattice expressions (`C07/D/Formula`) -/

inductive PosExpr (α : Type*) : Type _
  | var (a : α)
  | top
  | bot
  | sup (e f : PosExpr α)
  | inf (e f : PosExpr α)

namespace PosExpr

variable {α : Type*}

def vars : PosExpr α → Set α
  | var a => {a}
  | top | bot => ∅
  | sup e f | inf e f => e.vars ∪ f.vars

def eval {X : Type*} [Max X] [Min X] (one zero : X) (p : α → X) : PosExpr α → X
  | var a => p a
  | top => one
  | bot => zero
  | sup e f => eval one zero p e ⊔ eval one zero p f
  | inf e f => eval one zero p e ⊓ eval one zero p f

def kern {X : Type*} [Max X] [Min X] (hi lo : X) (p : α → X) (e : PosExpr α) : X :=
  e.eval (X := Xᵒᵈ) lo hi p

def interpret (p : α → Prop) (e : PosExpr α) : Prop := e.eval True False p

def Implies (e f : PosExpr α) : Prop := ∀ p : α → Prop, e.interpret p → f.interpret p

end PosExpr

/-! ## 2. Cone prices, cells, grids, events, nets, looms (`C07/A/*`, `C07/B/{Const,Legal}`) -/

namespace Cones

def harm (A c : ℝ) : ℝ := A * c / (A + c)
def cap (a c t : ℝ) : ℝ := harm (Real.exp t * a) c

def bandCC (I : Band) : Set ℝ := Set.Icc I.lo I.hi
def boxCC (B : Box) : Set (ℝ × ℝ) := bandCC B.band ×ˢ Set.Icc 0 B.h
def boxHalf (B : Box) : Set (ℝ × ℝ) := B.band.oc ×ˢ Set.Ioc 0 B.h

structure Price where
  level : ℝ → ℝ
  slope : ℝ → ℝ

namespace Price

def surplus (P : Price) (x : ℝ × ℝ) : ℝ := P.level x.1 - P.slope x.1 * x.2
def q (P : Price) (x : ℝ × ℝ) : ℝ := max (P.surplus x) 0
def frac (P : Price) (a c : ℝ) (x : ℝ × ℝ) : ℝ := min 1 (P.q x / cap a c x.1)

structure Valid (P : Price) (I : Band) : Prop where
  level : Continuous P.level
  slope : Continuous P.slope
  le : ∀ t ∈ bandCC I, Real.exp t ≤ P.slope t

def const (e l : ℝ) : Price := ⟨fun _ => e, fun _ => l⟩

end Price

structure Cell where
  box : Box
  u : ℝ
  u_nonneg : 0 ≤ u
  u_le : u ≤ box.h

namespace Cell

def closed (c : Cell) : Set (ℝ × ℝ) := bandCC c.box.band ×ˢ Set.Icc c.u c.box.h
def half (c : Cell) : Set (ℝ × ℝ) := c.box.band.oc ×ˢ Set.Ioc c.u c.box.h
def area (c : Cell) : ℝ := c.box.band.ell * (c.box.h - c.u)
def integral (c : Cell) (f : ℝ × ℝ → ℝ) : ℝ := ∫ x in c.half, f x
def floor (c : Cell) : Box := ⟨c.box.band, c.u, c.u_nonneg⟩

end Cell

structure Grid (L : Type*) where
  lo : L
  hi : L
  box : Box → L

structure Test where
  s : Finset ℕ
  price : Price

def Test.const (s : Finset ℕ) (e l : ℝ) : Test := ⟨s, Price.const e l⟩

inductive Atom
  | cone (t : Test)
  | box (b : Box)

abbrev Event := PosExpr Atom

def Event.coneConst (s : Finset ℕ) (e l : ℝ) : Event := PosExpr.var (Atom.cone (Test.const s e l))

structure Shape where
  Y : Finset ℕ
  Z : Finset ℕ
  a : ℕ → ℝ
  c : ℕ → ℝ

structure Pairing (Λ : Type*) where
  s : Finset ℕ
  j : ℕ → ℕ
  tag : ℕ → Λ → Λ

def Pairing.one {Λ : Type*} (i k : ℕ) : Pairing Λ := ⟨{i}, fun _ => k, fun _ g => g⟩

structure Grant (Λ : Type*) where
  b : Box
  g : ℕ → Λ
  y : ℕ → ℝ
  z : ℕ → ℝ

def Grant.cost {Λ : Type*} (r : Grant Λ) (s : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, (Real.exp t * r.y i + r.z i)

structure Grant.Valid {Λ : Type*} (r : Grant Λ) (B : Box) (s : Finset ℕ) : Prop where
  sub : r.b ≤ B
  y : ∀ i ∈ s, 0 ≤ r.y i
  z : ∀ i ∈ s, 0 ≤ r.z i

def Test.Allows {Λ : Type*} (t : Test) (r : Grant Λ) : Prop :=
  ∀ x ∈ boxCC r.b, r.cost t.s x.1 ≤ t.price.surplus x

def Atom.Allows {Λ : Type*} (e : Atom) (r : Grant Λ) : Prop :=
  match e with | .cone t => t.Allows r | .box b => r.b ≤ b

def Event.Allows {Λ : Type*} (e : Event) (r : Grant Λ) : Prop :=
  e.interpret fun v => v.Allows r

structure Net (Λ L : Type*) extends Grid L where
  y : ℕ → Λ → ℝ → L
  z : ℕ → Λ → ℝ → L

namespace Net

variable {Λ L : Type*} [Lattice L] [InfSet L] (n : Net Λ L)

def rect (p : Pairing Λ) (s : Finset ℕ) (r : Grant Λ) : L :=
  fjoin (n.box r.b) s fun i => n.y i (r.g i) (r.y i) ⊔ n.z (p.j i) (p.tag i (r.g i)) (r.z i)

def span (p : Pairing Λ) (s : Finset ℕ) (ok : Grant Λ → Prop) : L :=
  sInf (insert n.hi (n.rect p s '' {r | ok r}))

def cone (B : Box) (p : Pairing Λ) (t : Test) : L :=
  n.span p t.s fun r => r.Valid B t.s ∧ t.Allows r

def atom (B : Box) (p : Pairing Λ) : Atom → L
  | .cone t => n.cone B p t
  | .box b => n.box b

def event (B : Box) (p : Pairing Λ) (e : Event) : L :=
  e.kern n.hi (n.box B) (n.atom B p)

end Net

structure Loom (W : Coh) (Λ : Type*) where
  R : W.C.RF
  packY : ℕ → Box → ℝ → Λ → ℝ → W.G.Cut
  Z : W.C.Ob
  packZ : ℕ → Λ → ℝ → W.G.Cut

def Loom.obj {W : Coh} {Λ : Type*} (l : Loom W Λ) (B : Box) (w : ℝ) : W.C.Ob :=
  l.R.S B w * l.Z

def Loom.net {W : Coh} {Λ : Type*} (l : Loom W Λ) (B : Box) (w : ℝ) : Net Λ W.G.Cut where
  lo := ⊥
  hi := (W.η.ob (l.obj B w)).full
  box A := (W.η.arr (l.R.res B A w)).ker * (W.η.ob l.Z).full
  y i g d := l.packY i B w g d * (W.η.ob l.Z).full
  z i g d := (W.η.ob (l.R.S B w)).full * l.packZ i g d

def Test.Legal {Λ : Type*} (q : Test) (B : Box) (p : Pairing Λ) (A : SeedEcTower.HMat ℕ) : Prop :=
  ∀ i ∈ q.s, ∀ t ∈ bandCC B.band,
    q.price.level t < cap (A.diagonal i) (A.diagonal (p.j i)) t

def Atom.Legal {Λ : Type*} (v : Atom) (B : Box) (p : Pairing Λ) (A : SeedEcTower.HMat ℕ) : Prop :=
  match v with | .box _ => True | .cone q => q.Legal B p A

def Event.Legal {Λ : Type*} (e : Event) (B : Box) (p : Pairing Λ) (A : SeedEcTower.HMat ℕ) : Prop :=
  ∀ v ∈ e.vars, v.Legal B p A

def Event.tail {Λ : Type*} (e : Event) (s : Finset ℕ) (B : Box) (p : Pairing Λ) :
    Set (SeedEcTower.HMat ℕ) :=
  PenExt.dpHull s (e.Legal B p)

end Cones

/-! ## 3. Trials cells (`C07/E/Trials/Cell`) -/

namespace Trials

def δ : ℝ := 1 / 100

def D (e l : ℝ) (x : ℝ × ℝ) : ℝ := max (e - l * x.2) 0 / Real.exp x.1

def d (e l : ℝ) (x : ℝ × ℝ) : ℝ := Real.sqrt (Real.exp x.1) * D e l x

def rect (B : Box) : Set (ℝ × ℝ) := B.band.carrier ×ˢ Set.Ico 0 B.h

structure Width where
  y : ℚ
  z : ℚ
  y_pos : 0 < y
  z_pos : 0 < z

def Width.a (w : Width) : ℚ := w.y ^ 2
def Width.c (w : Width) : ℚ := w.z ^ 2

structure Width.Legal (w : Width) (B : Box) (e l : ℝ) : Prop where
  nonneg : 0 ≤ e
  slope : B.band.nuHi ≤ l
  small : e * (1 / (B.band.nuLo * (w.a : ℝ)) + 1 / (w.c : ℝ)) < 1 / 4

def Width.A (w : Width) (e l : ℝ) (x : ℝ × ℝ) : ℝ :=
  ((2 + 4 * δ + δ ^ 2) / 8) * ((w.c : ℝ) + Real.exp x.1 * (w.a : ℝ)) * D e l x /
    ((w.a : ℝ) * (w.c : ℝ))

def Width.b (w : Width) : ℝ := δ ^ 2 / (8 * (w.y : ℝ) * (w.z : ℝ))

def bipolar (f : Bool → ℝ) : ℝ := (f true + f false) / 2

def Width.signal (w : Width) (f : Bool → ℝ) : ℝ := (f true - f false) / (4 * w.b)

structure Trial where
  n : ℕ
  e : ℝ
  l : ℝ

inductive Bit
  | clock (A : Box)
  | success (t : Trial) (i : Fin 4) (s : Bool)

abbrev Expr := PosExpr Bit

structure Cell (C : Sheet) where
  box : Box
  w : ℕ → Width
  ρ : ℝ
  host : C.Ob
  gen : Bit → C.Cut

namespace Cell

variable {C : Sheet}

def kern (c : Cell C) : Expr → C.Cut := PosExpr.kern c.host.full ⊥ c.gen
abbrev clk (c : Cell C) (A : Box) : C.Cut := c.gen (.clock A)
abbrev win (c : Cell C) (t : Trial) (i : Fin 4) (s : Bool) : C.Cut := c.gen (.success t i s)
abbrev Legal (c : Cell C) (t : Trial) : Prop := (c.w t.n).Legal c.box t.e t.l
def mass [C.Length] (c : Cell C) (X : C.Cut) : ℝ := (c.host.rk - len X) / c.ρ

structure Good [C.Length] (c : Cell C) : Prop where
  ρ_pos : 0 < c.ρ
  repeat_width (w : Width) : ∃ᶠ n in atTop, c.w n = w
  rank : c.host.rk = c.ρ * c.box.mass
  gen_le (i) : c.gen i ≤ c.host.full
  imp {e f : Expr} (h : e.Implies f) : c.kern f ≤ c.kern e
  clock_mass {A} (h : A ≤ c.box) : c.mass (c.clk A) = A.mass
  clock_le {A B} (ha : A ≤ B) (hb : B ≤ c.box) : c.clk B ≤ c.clk A
  clock_disj {A B} (ha : A ≤ c.box) (hb : B ≤ c.box) (h : A.band.Disj B.band) :
    c.clk A ⊔ c.clk B = c.host.full
  moment_one {A} (ha : A ≤ c.box) {t} (ht : c.Legal t) (i) :
    bipolar (fun s => c.mass (c.clk A ⊔ c.win t i s)) =
      ∫ x in rect A, (c.w t.n).A t.e t.l x
  moment_pair {A} (ha : A ≤ c.box) {t u} (ht : c.Legal t) (hu : c.Legal u)
      (hne : t.n ≠ u.n) (i) :
    bipolar (fun s => bipolar (fun r => c.mass (c.clk A ⊔ c.win t i s ⊔ c.win u i r))) =
      ∫ x in rect A, (c.w t.n).A t.e t.l x * (c.w u.n).A u.e u.l x
  moment_dot {A} (ha : A ≤ c.box) {t u} (ht : c.Legal t) (hu : c.Legal u)
      (hne : t.n ≠ u.n) :
    (∑ i, (c.w t.n).signal (fun s =>
      (c.w u.n).signal (fun r => c.mass (c.clk A ⊔ c.win t i s ⊔ c.win u i r)))) =
      ∫ x in rect A, d t.e t.l x * d u.e u.l x

end Cell
end Trials

/-! ## 4. `VMark`, `PhaseV`, `Masks`, `Calibration`, `Primed`, `PrimedAll` (`C07/B/VMark/*`, `C07/D/Primed`) -/

def hmatDP (A : SeedEcTower.HMat ℕ) (s : Finset ℕ) : Prop :=
  A ∈ PenExt.dpDom s

def diagOn (s : Finset ℕ) (f : ℕ → ℝ) : SeedEcTower.HMat ℕ :=
  ∑ i ∈ s, f i • SeedEcTower.HMat.diagId {i}

def splitDP {α : Sort*} (y z : Finset ℕ)
    (x : SeedEcTower.HMat ℕ → SeedEcTower.HMat ℕ → α) (D : SeedEcTower.HMat ℕ) : α :=
  x (diagOn y D.diagonal) (diagOn z D.diagonal)

structure VMark (T : SeedEcTower.Tower) (h : SeedEcTower.Color)
    (W : Coh) [W.Here] (P : GoodSet) [RRegular W P] where
  q : PacketRF W P (h.curve T.E)
  V : TowerUnified.Pen T (R W P)

namespace VMark

variable {T : SeedEcTower.Tower} [T.CoreBridge] {h : SeedEcTower.Color}
  {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]

abbrev y (v : VMark T h W P) : Finset ℕ := v.V.supp

abbrev vertical (v : VMark T h W P) (B : Box) (w : ℝ) : TowerUnified.Pen T W.C :=
  v.V.push (CohExt.rVertexStrict W P (.slot B w))

abbrev yKer (v : VMark T h W P) (B : Box) (w : ℝ) (i : ℕ)
    (g : curveDyadic (h.curve T.E)) (b : ℝ) (A : SeedEcTower.HMat ℕ) : W.G.Cut :=
  v.q.cut (TowerUnified.HMatEquiv ℕ |>.symm A) B w (SeedC03.QMat.unitRow i) g b

def joint (v : VMark T h W P) (z : Finset ℕ) : TowerUnified.Pen T (R W P) := by
  classical
  let F := v.V
  let G := CohExt.nmarker W T z
  exact
    { supp := F.supp ∪ G.supp
      dom := PenExt.boxDom F.dom G.dom
      obj := fun D =>
        splitDP F.supp G.supp (fun A C => CohExt.rActOb W P (F.obj A) (G.obj C)) D
      map := fun D D' s =>
        let o := splitDP F.supp G.supp (fun A C => CohExt.rActOb W P (F.obj A) (G.obj C)) D
        let o' := splitDP F.supp G.supp (fun A C => CohExt.rActOb W P (F.obj A) (G.obj C)) D'
        letI : Nonempty (R W P).Arr := ⟨o.zero o'⟩
        let g := Classical.epsilon fun f : (R W P).Arr =>
          Arr.On f o o' ∧
          ∀ (i : SlotV) (A C A' C' : SeedEcTower.HMat ℕ) (s1 s2 : T.A),
            D = A + C → D' = A' + C' → s = s1 * s2 →
            (CohExt.rVertexStrict W P i).arr f =
              (CohExt.rVertexStrict W P i).arr (F.map A A' s1) * Narrow.widenArr (G.map C C' s2)
        if Arr.On g o o' then g else o.zero o'
      map_on := fun D D' s => by dsimp only; split_ifs with hf; exact hf; exact ⟨rfl, rfl⟩ }

abbrev vertex (v : VMark T h W P) (z : Finset ℕ) (i : SlotV) : TowerUnified.Pen T W.C :=
  (v.joint z).push (CohExt.rVertexStrict W P i)

abbrev slot (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ) : TowerUnified.Pen T W.C :=
  v.vertex z (.slot B w)

def loom (v : VMark T h W P) (A C : SeedEcTower.HMat ℕ) :
    Cones.Loom W (curveDyadic (h.curve T.E)) where
  R := PacketRFExt.rf v.q ((TowerUnified.HMatEquiv ℕ).symm A)
  packY i B w g d := PacketRFExt.axes v.q ((TowerUnified.HMatEquiv ℕ).symm A) i B w g d
  Z := CohExt.horiz W T.E C
  packZ i g d := CohExt.hdy W T.E h C i g d

def ker (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (x : SeedEcTower.HMat ℕ → SeedEcTower.HMat ℕ → W.G.Cut) :
    SeedEcTower.HMat ℕ → W.G.Cut :=
  PenExt.closeCut ((v.slot z B w).push W.η) (PenExt.dpDom (v.y ∪ z)) (splitDP v.y z x)

def eventKer (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Cones.Pairing (curveDyadic (h.curve T.E))) (e : Cones.Event) :
    SeedEcTower.HMat ℕ → W.G.Cut :=
  v.ker z B w fun A C => ((v.loom A C).net B w).event B m e

abbrev eventSlot (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Cones.Pairing (curveDyadic (h.curve T.E))) (e : Cones.Event) :
    TowerUnified.Pen T W.C :=
  PenExt.restrictDom (v.slot z B w) (e.tail (v.y ∪ z) B m)

abbrev eventQOn (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Cones.Pairing (curveDyadic (h.curve T.E))) (e : Cones.Event)
    (x : SeedEcTower.HMat ℕ → W.G.Cut) : TowerUnified.Pen T W.G :=
  PenExt.quot ((v.eventSlot z B w m e).push W.η) (fun D => v.eventKer z B w m e D ⊔ x D)

structure Compat (v : VMark T h W P) (ys : Finset ℕ) : Prop where
  obj {A : SeedEcTower.HMat ℕ} : hmatDP A ys → v.V.obj A = v.q.X ((TowerUnified.HMatEquiv ℕ).symm A)
  map_packet {A A' : SeedEcTower.HMat ℕ} {s i} : hmatDP A ys → hmatDP A' ys →
    s ∈ T.H (A' - A) → i ∈ ys → ∀ B w g b,
    (((v.vertical B w).push W.η).map A A' s).map (v.yKer B w i g b A) ≤ v.yKer B w i g b A'
  detect_packet {A : SeedEcTower.HMat ℕ} {i} {r : ℚ} {s t b} :
    hmatDP A ys → i ∈ ys → 0 < r → T.Pencil (r • SeedEcTower.HMat.diagId {i}) s t →
    b < A.diagonal i → ∀ B w g,
    PenExt.Detect ((v.vertical B w).push W.η) (v.yKer B w i g b)
      A (A + r • SeedEcTower.HMat.diagId {i}) s t

structure Actions (v : VMark T h W P) (ys : Finset ℕ) : Prop extends v.Compat ys where
  pd :
    ∀ ⦃u d s t⦄, u ∈ v.V.dom → d.On v.V.supp → d.Step → T.Pencil d s t →
      (v.V.col u d s t).Mono ∧ Sheet.Exact (v.V.col u d s t) (v.V.row u d s t) ∧
      (v.V.row u d s t).Epi
  pd_supp : v.V.supp = ys
  pd_dom : v.V.dom = PenExt.pdDom ys
  pd_linear {u} : u ∈ v.V.dom → ∀ a : SeedC03.KB,
    Arr.On (v.V.map u u (algebraMap SeedC03.KB T.A a)) (v.V.obj u) (v.V.obj u) ∧
    ∀ i : SlotV, (CohExt.rVertexStrict W P i).arr (v.V.map u u (algebraMap SeedC03.KB T.A a)) =
      ((rf W (v.V.obj u)).obj i).sca a

structure Valid (v : VMark T h W P) (ys : Finset ℕ) (c K : ℝ) : Prop extends v.Actions ys where
  full : PacketRFExt.Full v.q ys c K

end VMark

structure PhaseV (T : SeedEcTower.Tower) (W : Coh) [W.Here] (P : GoodSet)
    [RRegular W P] (G : QGroup) extends VMark T .E W P where
  proj : SeedEcTower.HMat ℕ → Box → ℝ → Set (Z G) → W.G.Arr
  intensity : Intensity G
  proj_on (A B w m) :
    Arr.On (proj A B w m)
      (PacketRFExt.gS q ((TowerUnified.HMatEquiv ℕ).symm A) B w)
      (PacketRFExt.gS q ((TowerUnified.HMatEquiv ℕ).symm A) B w)

namespace PhaseV

structure Axes (y : Finset ℕ) : Prop where
  nonempty : y.Nonempty
  mod : ∀ i ∈ y, i % 8 = 4

variable {T : SeedEcTower.Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup}

def phase (v : PhaseV T W P G) (A : SeedEcTower.HMat ℕ) : PhaseRF W P G where
  fam := PacketRFExt.rf v.q ((TowerUnified.HMatEquiv ℕ).symm A)
  proj := v.proj A
  intensity := v.intensity
  proj_on := v.proj_on A

structure Masks (v : PhaseV T W P G) (ys : Finset ℕ) : Prop where
  phase {A : SeedEcTower.HMat ℕ} : hmatDP A ys → (v.phase A).Valid
  proj_packet {A : SeedEcTower.HMat ℕ} : hmatDP A ys → ∀ B w ⦃m⦄, MeasurableSet m →
    ∀ ⦃i⦄, i ∈ ys → ∀ g b,
    (v.proj A B w m).map (v.yKer B w i g b A) ≤ v.yKer B w i g b A
  proj_map {A A' : SeedEcTower.HMat ℕ} {s} : hmatDP A ys → hmatDP A' ys →
    s ∈ T.H (A' - A) → ∀ B w ⦃m⦄, MeasurableSet m →
      Arr.comp (v.proj A' B w m) (((v.vertical B w).push W.η).map A A' s) =
      Arr.comp (((v.vertical B w).push W.η).map A A' s) (v.proj A B w m)
  proj_wall {A : SeedEcTower.HMat ℕ} {i} {r : ℝ} : hmatDP A ys → i ∈ ys →
    RatReal r → 0 ≤ r → ∀ B w ⦃m⦄, MeasurableSet m →
      let p : Wall ℤ := ⟨SeedC03.QMat.unitRow i, 0, r⟩
      let f := (CohExt.rGv W P (.slot B w)).arr (v.q.d p ((TowerUnified.HMatEquiv ℕ).symm A))
      Arr.comp (v.proj (A + TowerUnified.HMatEquiv ℕ p.wt) B w m) f =
      Arr.comp f (v.proj A B w m)

def mask (v : PhaseV T W P G) (z : Finset ℕ) (B : Box) (w : ℝ) (m : Set (Z G)) :
    SeedEcTower.HMat ℕ → W.G.Arr :=
  fun D =>
    splitDP v.y z (fun A C => v.proj A B w m * (W.η.ob (CohExt.horiz W T.E C)).id) D

def maskKer (v : PhaseV T W P G) (z : Finset ℕ) (B : Box) (w : ℝ) (m : Set (Z G))
    (D : SeedEcTower.HMat ℕ) : W.G.Cut :=
  (v.mask z B w m D).ker

structure CalPair (ys : Finset ℕ) (B : Box) (i j : ℕ) (e l : ℝ)
    (A : SeedEcTower.HMat ℕ) : Prop where
  mem : i ∈ ys
  fresh : j ∉ ys
  mod : j % 8 = 0
  nonneg : 0 ≤ e
  slope : B.band.nuHi ≤ l
  dp : hmatDP A (ys ∪ {j})
  small : ∀ t ∈ Cones.bandCC B.band, e < Cones.cap (A.diagonal i) (A.diagonal j) t

abbrev calQ (v : PhaseV T W P G) (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) (m : Set (Z G)) :
    TowerUnified.Pen T W.G :=
  v.eventQOn {j} B w (Cones.Pairing.one i j) (Cones.Event.coneConst {i} e l)
    (v.maskKer {j} B w m)

abbrev calGram (v : PhaseV T W P G) (Y : TowerUnified.Tests T (cohN W))
    (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) (m : Set (Z G))
    (A : SeedEcTower.HMat ℕ) : SeedEcTower.HMat ℕ :=
  PenExt.gram (v.calQ B w i j e l m) (fun S => (Y S).push (cohNuEta W)) Ob.rk A

private instance instLinearNarrow {C : Sheet} [C.Ab] {P : C.Ob → Prop} [Wide P]
    {K : Type*} [Field K] [C.Linear K] : (narrowSheet C P).Linear K where
  scalar a :=
    let s := Linear.scalar (C := C) a
    { app := fun X => Narrow.narrowArr (s.app X.1)
        (by rw [(s.on X.1).src]; exact X.2)
        (by rw [(s.on X.1).tgt]; exact X.2)
      on := fun X => ⟨Subtype.ext (s.on X.1).src, Subtype.ext (s.on X.1).tgt⟩
      natural := fun f => Narrow.widenArr_inj (s.natural (Narrow.widenArr f))
      stable := fun X U h => s.stable X.1 (Narrow.widenCut U) h }
  add X a b := Narrow.widenArr_inj (Linear.add X.1 a b)
  mul X a b := Narrow.widenArr_inj (Linear.mul X.1 a b)
  one X := Narrow.widenArr_inj (Linear.one (K := K) X.1)

structure Calibration (v : PhaseV T W P G) (Y : TowerUnified.Tests T (cohN W))
    (ys : Finset ℕ) (c : ℝ) : Prop where
  cross {B i j e l A m} (p : CalPair ys B i j e l A) (hm : MeasurableSet m) (w : ℝ) :
    v.calGram Y B w i j e l m A i j =
      (c * ∏ k ∈ ys.erase i, A.diagonal k) •
        ∫ x in (B.profile.piece m).hypo,
          Trials.D e l (x.1.t, x.2) • (Real.exp (x.1.t / 2) • (x.1.g : ℍ)) ∂v.intensity.μ

structure Primed [EvalTheory] (v : PhaseV T W P G) (ys : Finset ℕ) (K : ℝ)
    (R : Rotation (W.evalBase P) G) (Y : TowerUnified.Tests T (cohN W)) : Prop
    extends v.Valid ys 1 K, v.Masks ys, v.Calibration Y ys 1 where
  ready : ∀ ⦃A : SeedEcTower.HMat ℕ⦄, hmatDP A ys → (v.phase A).Ready R

structure PrimedAll [EvalTheory] (Y : TowerUnified.Tests T (cohN W)) (K : ℝ)
    (R : Rotation (W.evalBase P) G) : Prop where
  good : TestsExt.Good Y
  primed ⦃ys⦄ : Axes ys → ∃ v : PhaseV T W P G, v.Primed ys K R Y

end PhaseV

end Conjectures.Bsd.RadcomMegaC07C08
