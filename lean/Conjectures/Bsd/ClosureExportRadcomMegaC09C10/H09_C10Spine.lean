import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10.H08b_C09Spine

/-!
Faithful explicit signature export for `C10.Spine`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
`C08/Section/OptimalDefs.lean`, `C11/Match/{StageA,TraceTest}.lean`,
`C11/WordGrid/Defs.lean`, `C11/World/{Raw,Word,Law,Probe,Compare,Realize,Sim,Ready,Translate,RigGuard}.lean`,
`C12/Diag/{Pack,Bare}.lean`, `C10/Spine.lean`.
-/
noncomputable section
namespace Conjectures.Bsd.RadcomMegaC09C10
open Filter Set Topology
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC10C13 Conjectures.Bsd.SeedC10C13b Conjectures.Bsd.SeedC10C13c
open Conjectures.Bsd.RadcomC09C10

/-! ## 1. `CoreAction.Optimal` (`C08/Section/OptimalDefs.lean:13`) -/

class CoreScaling {W : SeedC03.Coh} {G : QGroup} (Φ : CoreAction W G) : Prop where
  reg {A X} : Φ.Code A X → ∀ z, W.Reg A (Φ.tr A X z)
  deg {A X} : Φ.Code A X → ∀ z, W.deg A (Φ.tr A X z) = z.R * W.deg A X

class CoreOptimal {W : SeedC03.Coh} {G : QGroup} (Φ : CoreAction W G) : Prop
    extends Φ.Basic, CoreScaling Φ where
  ends {A : W.C.Ob} {a b : W.G.Cut} (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i)) (t : ℝ) :
    Φ.Code A (((W.D A).restrict (· ∈ Icc a b)).PHi p t) ∧
    Φ.Code A (((W.D A).restrict (· ∈ Icc a b)).PLo p t)

/-! ## 2. Joint limits, Shifted, Pack, Slide, Bare, and Rig (`C12/Diag/{Pack,Bare}.lean`) -/

namespace Diag

abbrev Joint {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (V D : SeedC03.Coh) [V.Core] [D.Core] (up : UPBundle U (fun _ : ι => V.G)) :=
  RadcomC09C10.Limit U (fun _ : ι => V) D up

class Shifted {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {V D : SeedC03.Coh} [V.Here] [D.Here] {up : UPBundle U (fun _ : ι => V.G)}
    (L : Joint U V D up) : Prop where
  lines : L.toUltra.Lines (fun _ => V.place none) (D.place none)

inductive Fit {ι : Type*} {W V : SeedC03.Coh} [W.Strict] [V.Strict]
    (F : W.Strong V) (U : Ultrafilter ι) : (ι → W.C.Ob) → (ι → V.C.Ob) → Prop where
  | of_ae {n b} (h : ∀ᶠ i in U, W.Neutral (n i) ∧
      V.η.ob (b i) = F.g.ob (W.η.ob (n i))) : Fit F U n b
  | zero : Fit F U 0 0
  | one : Fit F U 1 1
  | mul {n n' b b'} : Fit F U n b → Fit F U n' b' → Fit F U (n * n') (b * b')
  | plus {n n' b b'} : Fit F U n b → Fit F U n' b' →
      Fit F U (fun i => Ob.plus (n i) (n' i)) (fun i => Ob.plus (b i) (b' i))
  | line (v : V.Place) (t : ℝ) : Fit F U 1 (fun _ => v.line t)

structure Pack {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : SeedC03.Coh} [W.Strict] [V.Core] [D.Core]
    {up : UPBundle U (fun _ : ι => V.G)}
    (F : W.Strong V) (L : Joint U V D up) where
  b : L.toUltra.BLink
  n : ι → W.C.Ob
  fit : Fit F U n b.src

namespace Pack
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W V D : SeedC03.Coh} [W.Strict] [V.Core] [D.Core]
  {up : UPBundle U (fun _ : ι => V.G)}
  {F : W.Strong V} {L : Joint U V D up}

abbrev base (P : Pack F L) : D.G.Ob := D.η.ob P.b.tgt
def NL (P : Pack F L) : Prop := ∀ᶠ i in U, P.b.src i = F.c.ob (P.n i)

structure Quote (P : Pack F L) (xs : ι → W.G.Cut) (x : D.G.Cut) (t : ℝ) : Prop where
  clear : ∀ᶠ i in U, W.Clear (P.n i) (xs i)
  reg : ∀ᶠ i in U, V.Reg (P.b.src i) (F.g.cut (xs i))
  cut : P.b.g.Cut (fun i => F.g.cut (xs i)) x
  lim : Tendsto (fun i => V.deg (P.b.src i) (F.g.cut (xs i))) U (𝓝 t)

def Price (P : Pack F L) (x : D.G.Cut) (t : ℝ) : Prop :=
  ∃ xs u, Quote P xs x u ∧ t ≤ u

def Wit (P : Pack F L) (x : D.G.Cut) : Prop :=
  Price P x (D.deg P.b.tgt x)

structure Graph (P Q : Pack F L) (f : D.G.Arr) : Prop where
  integral : D.Integral P.b.tgt Q.b.tgt f
  wit : ∃ PQ : Pack F L,
    (∀ i, PQ.b.src i = Ob.plus (P.b.src i) (Q.b.src i)) ∧
    PQ.b.tgt = Ob.plus P.b.tgt Q.b.tgt ∧
    (∀ i, PQ.n i = Ob.plus (P.n i) (Q.n i)) ∧
    Wit PQ f.graph

structure Same (P Q : Pack F L) : Prop where
  eq : P.b.tgt = Q.b.tgt
  integral : D.Integral P.b.tgt Q.b.tgt P.base.id

end Pack

structure RawSlice (C : Sheet) where
  host : C.Ob
  mid : C.Ob
  obj : C.Ob
  i : C.Arr
  p : C.Arr

def RawSlice.Valid {C : Sheet} (s : RawSlice C) : Prop :=
  Arr.On s.mid.id s.mid s.mid ∧ Arr.On s.i s.mid s.host ∧ s.i.Mono ∧
    Arr.On s.p s.mid s.obj ∧ s.p.Epi

def RawSlice.lo {C : Sheet} (s : RawSlice C) : C.Cut := s.i.map (s.p.comap ⊥)
def RawSlice.hi {C : Sheet} (s : RawSlice C) : C.Cut := s.i.im

def CohSliceSat (W : SeedC03.Coh) (s : RawSlice W.C) : Prop :=
  s.Valid ∧ W.Bundle s.host ∧ W.Bundle s.obj ∧ W.Saturated s.host s.hi

structure Placed {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : SeedC03.Coh} [W.Strict] [V.Core] [D.Core]
    {up : UPBundle U (fun _ : ι => V.G)} {G : QGroup}
    {F : W.Strong V} {L : Joint U V D up}
    (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop where
  nl : P.NL
  bundle (z) : D.Bundle (B z)
  eta (z) : D.η.ob (B z) = P.base

structure Dancing {ι : Type*} {W : SeedC03.Coh} {G : QGroup}
    (Φ : CoreAction W G) (U : Ultrafilter ι) (A : ι → W.C.Ob)
    (x : ZSeq G ι → ι → W.G.Cut) : Prop where
  code (z) : ∀ᶠ i in U, Φ.Code (A i) (x z i)
  tr (z : ZSeq G ι) : ∀ᶠ i in U, Φ.tr (A i) (x (ZSeq.const 1) i) (z i) = x z i

def rotated {ι : Type*} {W : SeedC03.Coh} [W.Here] {G : QGroup}
    (c : ι → ℝ) (z : ZSeq G ι) (A : ι → W.C.Ob) (i : ι) : W.C.Ob :=
  (W.place none).shift ((z i).R * c i) (A i)

structure Slide {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : SeedC03.Coh} [W.Strict] [V.Core] [D.Core]
    {up : UPBundle U (fun _ : ι => V.G)}
    (F : W.Strong V) (L : Joint U V D up) (G : QGroup) where
  host : ι → W.C.Ob
  clear : ι → RawSlice W.C
  slice : ZSeq G ι → ι → RawSlice W.C
  shadow : Pack F L
  link : ZSeq G ι → L.toUltra.BLink

def SlideShows {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : SeedC03.Coh} [W.Here] [V.Core] [D.Core]
    {up : UPBundle U (fun _ : ι => V.G)} {G : QGroup}
    {F : W.Strong V} {L : Joint U V D up}
    (s : Slide F L G) (Φ : CoreAction W G) (c : ι → ℝ)
    (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop :=
  Placed P B ∧ s.shadow.NL ∧ Pack.Same s.shadow P ∧
  (∀ᶠ i in U, (s.clear i).host = s.host i) ∧
  (∀ᶠ i in U, CohSliceSat W (s.clear i)) ∧
  (∀ᶠ i in U, (s.clear i).obj = s.shadow.n i) ∧
  (∀ᶠ i in U, W.Clear (s.host i) (W.η.cut (s.clear i).lo)) ∧
  (∀ᶠ i in U, W.Clear (s.host i) (W.η.cut (s.clear i).hi)) ∧
  (∀ z, ∀ᶠ i in U, (s.slice z i).host = s.host i) ∧
  (∀ z, ∀ᶠ i in U, CohSliceSat W (s.slice z i)) ∧
  Dancing Φ U s.host (fun z i => W.η.cut (s.slice z i).lo) ∧
  Dancing Φ U s.host (fun z i => W.η.cut (s.slice z i).hi) ∧
  (∀ z, ∀ᶠ i in U, (s.link z).src i = F.c.ob (rotated c z (fun j => (s.slice z j).obj) i)) ∧
  (∀ z, (s.link z).tgt = B z)

structure Bare {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : SeedC03.Coh} [W.Here] [V.Core] [D.Core]
    {up : UPBundle U (fun _ : ι => V.G)} {G : QGroup}
    {F : W.Strong V} {L : Joint U V D up}
    (Φ : CoreAction W G) (c : ι → ℝ) (P : Pack F L) (B : ZSeq G ι → D.C.Ob) : Prop
    extends Placed P B where
  exists_slide : ∃ s : Slide F L G, SlideShows s Φ c P B

abbrev RigFamily {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : SeedC03.Coh} [W.Here] [V.Core] [D.Core]
    {up : UPBundle U (fun _ : ι => V.G)}
    (F : W.Strong V) (L : Joint U V D up) (G : QGroup) :=
  (ι → ℝ) → Pack F L → (ZSeq G ι → D.C.Ob) → Prop

structure Admissible {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : SeedC03.Coh} [W.Here] [V.Core] [D.Core]
    {up : UPBundle U (fun _ : ι => V.G)} {G : QGroup}
    {F : W.Strong V} {L : Joint U V D up}
    (Φ : CoreAction W G) (S : RigFamily F L G) : Prop where
  bare {c P B} : S c P B → Bare Φ c P B
  mul {c d P Q B C} : S c P B → S d Q C →
    ∀ PQ : Pack F L, PQ.b.tgt = P.b.tgt * Q.b.tgt →
      S (c + d) PQ (fun z => B z * C z)

/-- Maximal multiplicative vertical witness family (`C12/Diag/Bare.lean:133`). -/
structure Rig {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : SeedC03.Coh} [W.Here] [V.Core] [D.Core]
    {up : UPBundle U (fun _ : ι => V.G)} {G : QGroup}
    (F : W.Strong V) (L : Joint U V D up) (Φ : CoreAction W G) where
  family : RigFamily F L G
  maximal : Maximal (Admissible Φ) family

end Diag

/-! ## 3. `C11.StageA`, `Realize`, `Sim`, `Ready`, `worldGuard` (`C11/*`) -/

namespace C11

structure QEuler (σ : Type) where
  word (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    SeedC03.HMat (I × σ) → SeedC03.HMat (I × σ) → ℝ

def QEuler.IsSymm {σ : Type} (e : QEuler σ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (X Y : SeedC03.HMat (I × σ)), e.word I X Y = e.word I Y X

structure Raw {C : Sheet} [C.Tensor] (W : C.Ob) (σ : Type) extends Quat W σ where
  e : QEuler σ

structure Guard (C : Sheet) [C.Tensor] where
  Holds {W : C.Ob} {σ : Type} [Fintype σ] [DecidableEq σ] : Raw W σ → Prop

structure Vis {C : Sheet} [C.Tensor] (W : C.Ob) where
  mem {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    (W.word I).Col → C.Cut → Prop

structure Corr (U : Type) where
  val {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] : (I → U) → ℝ

def combine {I σ : Type} [Finite I] [Finite σ] (x : I → SeedC03.QCol σ) :
    SeedC03.QCol (I × σ) :=
  C09.qmatOfFun fun ij k => (x ij.1).toMatrix ij.2 k

def quatWords {C : Sheet} [C.Tensor] {W : C.Ob} {σ : Type} [Finite σ]
    (w : Quat W σ) : Words W (SeedC03.QCol σ) where
  chart {I} _ _ _ x := { D := fun A =>
    { Reg := (w.chart I).Reg A
      deg := fun X =>
        let M := ((w.chart I).deg A X).mat.toMatrix
        letI : Fintype σ := Fintype.ofFinite σ
        (∑ i : I, ∑ j : σ, ∑ i' : I, ∑ j' : σ,
          (star ((combine x).toMatrix (i, j) ()) * M (i, j) (i', j') *
            (combine x).toMatrix (i', j') ())).re } }

/-- Permutation slope (`C05/Perm/Charge.lean:29`). -/
def permSlope {I : Type*} [Fintype I] (π : Equiv.Perm I) (x y : I → ℝ) : ℝ :=
  (∑ i, x i * y (π i)) / Real.sqrt (Fintype.card I)

/-- Permutations and weights for the Gaussian Euler model (`C05/FrameBridge/Lane.lean:11`). -/
structure LaneData (Λ : Type) (r : ℕ) where
  w : Λ → ℝ
  π : Λ → Equiv.Perm (Fin r)
  centered : Bool

namespace LaneData
variable {Λ : Type} [Fintype Λ] {r : ℕ} (d : LaneData Λ r)
def dot (x y : Λ → ℝ) : ℝ := ∑ i, d.w i * (x i * y i)
def raw (z : Twin r) (i : Λ) : ℝ := permSlope (d.π i) z.1 z.2
def mean (z : Twin r) : ℝ := ∑ i, d.w i * d.raw z i
def c (z : Twin r) (i : Λ) : ℝ :=
  if d.centered then d.raw z i - d.mean z else d.raw z i
def polar (z u : Twin r) (i : Λ) : ℝ :=
  (d.c (z.1, u.2) i + d.c (u.1, z.2) i) / 2
def model (k : ℝ) (z u : Twin r) : ℝ :=
  d.dot (d.c z) (d.c u) - k * d.dot (d.polar z u) (d.polar z u)
def quart (z : Twin r) : ℝ := (∑ i, z.1 i ^ 4) + ∑ i, z.2 i ^ 4
def rawSq (z : Twin r) : ℝ := d.dot (d.raw z) (d.raw z)
def errorScale (z u : Twin r) : ℝ :=
  (quart z + quart u) / r + d.rawSq (z.1, u.2) + d.rawSq (u.1, z.2)
structure Valid : Prop where
  pos : 0 < r
  nonneg (i) : 0 ≤ d.w i
  sum : ∑ i, d.w i = 1
end LaneData

structure StageA (C : Sheet) [C.Length] [C.Complete] [C.Tensor] [C.Linear KB] where
  r : ℕ
  n : ℕ
  Λ : Type
  fintype : Fintype Λ
  decEq : DecidableEq Λ
  P : PermObj C Λ (Fin r)
  raw : Raw P.X.total (Fin r × Bool)
  T : Twin r →ₗ[ℝ] SeedC03.QCol (Fin r × Bool)
  grid : WordGrid P.X.total ((Fin r × Bool) ⊕ Unit) Λ (Fin r → ℝ)

namespace StageA
variable {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Linear KB] (A : StageA C)

local instance stageAFintype (B : StageA C) : Fintype B.Λ := B.fintype
local instance stageADecEq (B : StageA C) : DecidableEq B.Λ := B.decEq

def lane : LaneData A.Λ A.r where
  w l := (A.P.X.part l).rk
  π := A.P.π
  centered := true

structure Valid [C.Rectangle] (β : Beta) (K γ ε : ℝ) : Prop where
  lane : A.lane.Valid
  n : 0 < A.n
  rk : A.P.X.total.rk = 1
  sym : A.raw.e.IsSymm
  width : A.P.GoodWidth K γ A.n
  euler (z u : Twin A.r) :
    |A.raw.e.word Unit
      ((C09.qmatOfFun fun (ij : Unit × (Fin A.r × Bool)) (_ : Unit) =>
        (A.T z).toMatrix ij.2 ()).cov)
      ((C09.qmatOfFun fun (ij : Unit × (Fin A.r × Bool)) (_ : Unit) =>
        (A.T u).toMatrix ij.2 ()).cov)
      - A.lane.model β.val z u| ≤ ε * A.lane.errorScale z u
  grid_lane (l : A.Λ) :
    (A.grid.letter.color (fun x => if x = l then (1 : KB) else 0)).arr =
      Arr.comp (A.P.X.inc l) (A.P.X.pr l)

structure ValidSeq [C.Rectangle] (β : Beta) (l : Filter ℕ) (A : ℕ → StageA C) : Prop where
  large : Tendsto (fun i => (A i).n) l atTop
  valid : ∃ (K γ : ℝ) (ε : ℕ → ℝ), 1 ≤ K ∧ 0 < γ ∧
    Tendsto ε l (𝓝 0) ∧ ∀ i, 0 ≤ ε i ∧ (A i).Valid β K γ (ε i)

end StageA

inductive WaveMode (G : QGroup) (ι : Type*) (P : Type)
  | blank
  | V (u : P) (z : ZSeq G ι)
  | H (u : P)

structure Realize {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W T D : SeedC03.Coh} [W.Strict] [T.Core] [D.Core]
    {up : UPBundle U (fun _ : ι => T.G)}
    (G : QGroup) (F : W.Strong T) (L : Diag.Joint U T D up) (P : Type) where
  blank : Diag.Pack F L
  H : P → Diag.Pack F L
  V : P → ZSeq G ι → D.C.Ob

def Realize.Ready {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W T D : SeedC03.Coh} [W.Here] [T.Core] [D.Core]
    {up : UPBundle U (fun _ : ι => T.G)} {G : QGroup} {Φ : CoreAction W G}
    {F : W.Strong T} {L : Diag.Joint U T D up} {P : Type}
    (r : Realize G F L P) (M : Diag.Rig F L Φ) : Prop :=
  ∀ p : P, ∃ c, M.family c r.blank (r.V p)

def Realize.Sim {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W T D : SeedC03.Coh} [W.Here] [T.Core] [D.Core] [D.G.Complete]
    {up : UPBundle U (fun _ : ι => T.G)} {G : QGroup}
    {F : W.Strong T} {L : Diag.Joint U T D up} {σ : Type} [Finite σ]
    (r : Realize G F L (SeedC03.QCol σ)) {X : D.G.Ob}
    (w : Words X (SeedC03.QCol σ)) (β : ℝ) (c : Corr (SeedC03.QCol σ)) (v : Vis X) : Prop :=
  r.blank.NL ∧
  (∀ p, D.Bundle (r.H p).b.tgt ∧ D.η.ob (r.H p).b.tgt = X) ∧
  (∀ p z, D.Bundle (r.V p z) ∧ D.η.ob (r.V p z) = X) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {p : I → SeedC03.QCol σ} {A : (X.word I).Col} {x}, (w.chart p).Reg A x → v.mem A x) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : (X.word I).Col} {x}, v.mem A x → x ≤ A.total.full)

def worldGuard {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W T D : SeedC03.Coh} [W.Here] [T.Core] [D.Core]
    {up : UPBundle U (fun _ : ι => T.G)}
    {G : QGroup} {Φ : CoreAction W G}
    {F : W.Strong T} {L : Diag.Joint U T D up}
    (M : Diag.Rig F L Φ) (β : Beta) : Guard D.G where
  Holds {X σ} _ _ w :=
    ∃ (r : Realize G F L (SeedC03.QCol σ)) (v : Vis X),
      r.Sim (quatWords w.toQuat) β.val
        ⟨fun {I} _ _ _ p => w.e.word I (combine p).cov (combine p).cov⟩ v ∧
      r.Ready M

end C11

namespace C10

/-- `C10.Spine` provider class (`C10/Spine.lean:13`). -/
class Spine [UPTheory] : Prop where
  realize
      {W V : SeedC03.Coh} [W.Here] [W.Scaled] [V.Here] [W.Linear KB] [V.Linear KB]
      {Uj : Ultrafilter ℕ} [FreeUl Uj]
      {upJ : UPBundle Uj (fun _ : ℕ => W.G)}
      {J : Diag.Joint Uj W V upJ} [Diag.Shifted J]
      (δ : Coh.Ultra.Const J.toUltra) [δ.toMap.Here] [δ.toMap.Linear KB]
      {G : QGroup} (hG : G.Full) {a : ℕ} (r : Room W G a)
      (hp : @HasPerm r.N r.length r.complete)
      [r.Good] [CoreOptimal r.Φ] :
    ∃ (ι : Type 1) (U : Ultrafilter ι), FreeUl U ∧
    ∃ (D : SeedC03.Coh) (_ : D.Here) (_ : D.Linear KB),
    ∃ (upL : UPBundle U (fun _ : ι => V.G))
      (L : Diag.Joint U V D upL), Diag.Shifted L ∧
      ∃ (_ : upL.D.Linear KB), Coh.Ultra.Linear L.toUltra KB ∧
    ∃ (M : Diag.Rig δ.toStrong L r.Φ) (β : Beta) (A : ℕ → C11.StageA D.G),
      β.val = (a : ℝ)⁻¹ ∧ C11.StageA.ValidSeq β atTop A ∧
      ∀ n, (C11.worldGuard M β).Holds (A n).raw

end C10
end Conjectures.Bsd.RadcomMegaC09C10
