import Mathlib
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P01_Foundation
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P03_C09Room
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P04_DiagRig

/-!
Faithful `C11` World/StageA/Sim/Guard and `C10.Spine` mirroring
`OAI/NumberTheory/BSD/RADCOM/C11/World/{Word,Law,Probe,Raw,Realize,Sim,Ready,Guard,RigGuard}.lean`,
`C11/WordGrid/Defs.lean`, `C11/Sec/Grid.lean`, `C11/Match/StageA.lean`,
`C05/EI/Defs.lean`, `C09/Chart/PressureDefs.lean`, and `C10/Spine.lean` verbatim —
including ALL 15 fields of `StageA.Valid` and ALL 5 fields of `Realize.Sim`!
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PatchC09C13Faithful

open Filter Set Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 (QGroup Z)
open Conjectures.Bsd.SeedC08 (CoreAction)
open Conjectures.Bsd.SeedC10C13 (Beta Twin)
open Conjectures.Bsd.RadcomMegaC07C08 (FreeUl cohN)

universe u

namespace C11

/-! ## 1. Words, Charts, Columns, Flags, and Energy-Inequality laws (`C11/World/{Word,Law,Probe}`, `C05/EI/Defs`) -/

def wordOb {C : Sheet} [C.Tensor] (W : C.Ob) (I : Type) [Fintype I] : C.Ob :=
  finTen Finset.univ fun _ : I => W

def wordRename {C : Sheet} [C.Tensor] (W : C.Ob) {I J : Type} [Fintype I] [Fintype J]
    (e : J ≃ I) : C.Arr :=
  letI : Nonempty C.Arr := ⟨W.id⟩
  Classical.epsilon fun f : C.Arr => Arr.On f (wordOb W I) (wordOb W J) ∧ f.Iso

def wordSplit {C : Sheet} [C.Tensor] (W : C.Ob) {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (e : J ⊕ K ≃ I) : C.Arr :=
  letI : Nonempty C.Arr := ⟨W.id⟩
  Classical.epsilon fun f : C.Arr => Arr.On f (wordOb W I) (wordOb W J * wordOb W K) ∧ f.Iso

def combine {I σ : Type} [Finite I] [Finite σ] (x : I → QCol σ) : QCol (I × σ) :=
  SeedC03.QMat.of (fun ij k => x ij.1 ij.2 k) <| by
    letI := Fintype.ofFinite I
    letI := Fintype.ofFinite σ
    exact ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

def separate {I σ : Type} [Finite σ] (x : QCol (I × σ)) (i : I) : QCol σ :=
  SeedC03.QMat.of (fun j k => x (i, j) k) <| by
    letI := Fintype.ofFinite σ
    exact ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

def UQuat : Type := {q : ℍ // ‖q‖ = 1}

structure PProbe where
  q : UQuat
  x : Fin 2 → ℝ

def PProbe.zero : PProbe := ⟨⟨1, norm_one⟩, 0⟩

def PProbe.translate {G : QGroup} (p : PProbe) (z : Z G) : PProbe :=
  ⟨⟨p.q.1 * (z.g : ℍ), by rw [norm_mul, p.q.2, SeedC07.QGroup.norm_coe, mul_one]⟩,
    fun j => p.x j * z.R⟩

def quatTranslate {G : QGroup} {σ : Type} (x : QCol σ) (z : Z G) : QCol σ :=
  SeedC03.QMat.of (fun i j => x i j * (z.g : ℍ)) <| by
    obtain ⟨s, t, h⟩ := x.isFinite
    exact ⟨s, t, fun i j nz => h (fun h0 => nz (by simp [h0]))⟩

/-- Finite chain of cuts inside an object (`C03/Slope/Grade.lean`). -/
structure FChain {C : Sheet} (W : C.Ob) where
  k : ℕ
  cut : Fin (k + 1) → C.Cut
  mono : Monotone cut
  bot_eq : cut 0 = ⊥
  top_eq : cut ⟨k, Nat.lt_succ_self k⟩ = W.full

def FChain.mass {C : Sheet} [C.Length] {W : C.Ob} (c : FChain W) (i : Fin c.k) : ℝ :=
  len (c.cut i.succ) - len (c.cut i.castSucc)

/-- Finite weighted flag of cuts inside `W` (`ShaFiniteness/Flags/Canonical.lean`). -/
structure FinFlag {C : Sheet} (W : C.Ob) where
  m : ℕ
  cut : Fin m → C.Cut
  wt : Fin m → ℝ
  le (i) : cut i ≤ W.full
  wt_nonneg (i) : 0 ≤ wt i

def FinFlag.size {C : Sheet} [C.Length] {W : C.Ob} (F : FinFlag W) : ℝ :=
  Real.sqrt (∑ i, ∑ j, F.wt i * F.wt j * len (F.cut i ⊓ F.cut j))

def FinFlag.pair {C : Sheet} [C.Length] {W : C.Ob} (F G : FinFlag W) : ℝ :=
  ∑ i, ∑ j, F.wt i * G.wt j * len (F.cut i ⊓ G.cut j)

def FinFlag.dist {C : Sheet} [C.Length] {W : C.Ob} (F G : FinFlag W) : ℝ :=
  Real.sqrt (max 0 (F.pair F + G.pair G - 2 * F.pair G))

structure ColFrame {C : Sheet} (W : C.Ob) where
  I : Type
  fin : Fintype I
  total : C.Ob
  part : I → C.Ob
  eq_part : ∀ i, part i = W

def ColFrame.one {C : Sheet} (W : C.Ob) : ColFrame W :=
  ⟨Unit, inferInstance, W, fun _ => W, fun _ => rfl⟩

/-- Degree chart valued in `V` over column frames of `W` (`C09/Chart/Defs.lean`). -/
structure DegChart {C : Sheet} (W : C.Ob) (V : Type*) where
  D : ColFrame W → Deg C.Cut V

def DegChart.Reg {C : Sheet} {W : C.Ob} {V : Type*} (c : DegChart W V) (A : ColFrame W)
    (x : C.Cut) : Prop := (c.D A).Reg x

def DegChart.deg {C : Sheet} {W : C.Ob} {V : Type*} (c : DegChart W V) (A : ColFrame W)
    (x : C.Cut) : V := (c.D A).deg x

def DegChart.d {C : Sheet} {W : C.Ob} {V : Type*} (c : DegChart W V) (A : ColFrame W) : V :=
  (c.D A).deg A.total.full

def DegChart.fd {C : Sheet} [C.Length] {W : C.Ob} (c : DegChart W ℝ) (A : ColFrame W)
    (F : FinFlag A.total) : ℝ :=
  ∑ i, F.wt i * c.deg A (F.cut i)

def DegChart.FinReg {C : Sheet} {W : C.Ob} {V : Type*} (c : DegChart W V) (A : ColFrame W)
    (F : FinFlag A.total) : Prop :=
  ∀ i, c.Reg A (F.cut i)

def DegChart.energy {C : Sheet} [C.Length] {W : C.Ob} (c : DegChart W ℝ) (A : ColFrame W) : EReal :=
  ⨆ F : FinFlag A.total, ⨆ _ : c.FinReg A F, ((c.fd A F - F.size ^ 2 / 2 : ℝ) : EReal)

def DegChart.betweenV {C : Sheet} [C.Length] {W : C.Ob} (c : DegChart W ℝ) (A : ColFrame W)
    (ch : FChain A.total) : ℝ :=
  ∑ i : Fin ch.k,
    let m := ch.mass i
    if m = 0 then 0 else ((c.deg A (ch.cut i.succ) - c.deg A (ch.cut i.castSucc)) ^ 2) / m

def DegChart.withinV {C : Sheet} [C.Length] {W : C.Ob} (c : DegChart W ℝ) (A : ColFrame W)
    (ch : FChain A.total) : EReal :=
  2 * c.energy A - (c.betweenV A ch : EReal)

def DegChart.ChainReg {C : Sheet} {W : C.Ob} {V : Type*} (c : DegChart W V) (A : ColFrame W)
    (ch : FChain A.total) : Prop :=
  ∀ i, c.Reg A (ch.cut i)

def DegChart.Integral {C : Sheet} [C.Length] {W : C.Ob} (c : DegChart W ℝ)
    (A B : ColFrame W) (f : C.Arr) : Prop :=
  Arr.On f A.total B.total ∧
  (∀ {x}, c.Reg A x → c.Reg B (f.map x)) ∧
  (∀ {y}, c.Reg B y → c.Reg A (f.comap y)) ∧
  (∀ {x}, c.Reg A x → c.deg A x ≤ c.deg B (f.map x) + c.deg A (x ⊓ f.ker))

def DegChart.Scalars {C : Sheet} [C.Length] [C.Linear KB] {W : C.Ob}
    (c : DegChart W ℝ) (K : Type*) [Field K] [C.Linear K] : Prop :=
  ∀ (A : ColFrame W) (a : K), c.Integral A A (A.total.sca a)

def DegChart.map {C : Sheet} {W : C.Ob} {V V' : Type*} (c : DegChart W V) (f : V → V') :
    DegChart W V' :=
  ⟨fun A => ⟨(c.D A).Reg, fun x => f ((c.D A).deg x)⟩⟩

structure Words {C : Sheet} [C.Tensor] (W : C.Ob) (U : Type) where
  letter : U → DegChart W ℝ
  chart {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    (I → U) → DegChart (wordOb W I) ℝ

def Words.Law {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] {W : C.Ob} {U : Type}
    (w : Words W U) : Prop :=
  (∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p q : I → U) (A x),
    (w.chart p).Reg A x ↔ (w.chart q).Reg A x) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U) (A),
    (w.chart p).Reg A ⊥ ∧ (w.chart p).deg A ⊥ = 0) ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U) (A x y),
    (w.chart p).Reg A x → (w.chart p).Reg A y →
    (w.chart p).Reg A (x ⊓ y) ∧ (w.chart p).Reg A (x ⊔ y) ∧
    (w.chart p).deg A (x ⊓ y) + (w.chart p).deg A (x ⊔ y) ≥
      (w.chart p).deg A x + (w.chart p).deg A y)

def Words.Spectator {C : Sheet} [C.Tensor] [C.Length] {W : C.Ob} {U : Type} [Zero U]
    (w : Words W U) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A : ColFrame (wordOb W I)) (x),
    (w.chart (fun _ : I => (0 : U))).Reg A x → (w.chart (fun _ : I => (0 : U))).deg A x = 0

def Words.Scalars {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB] {W : C.Ob} {U : Type}
    (w : Words W U) (K : Type*) [Field K] [C.Linear K] : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U),
    (w.chart p).Scalars K

def Words.ZeroTotal {C : Sheet} [C.Tensor] [C.Length] {W : C.Ob} {U : Type}
    (w : Words W U) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U) (A),
    (w.chart p).d A = 0

/-! ## 2. `QEuler`, `Quat`, `Raw`, `Raw.Valid` with real `EIGood` (`C11/World/Raw.lean`, `C05/EI/Defs.lean`) -/

structure QEuler (σ : Type) where
  word (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    SeedC03.HMat (I × σ) → SeedC03.HMat (I × σ) → ℝ

def QEuler.IsSymm {σ : Type} (e : QEuler σ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (X Y : SeedC03.HMat (I × σ)), e.word I X Y = e.word I Y X

structure Quat {C : Sheet} [C.Tensor] (W : C.Ob) (σ : Type) where
  letter : DegChart W (SeedC03.HMat (Unit × σ))
  chart (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    DegChart (wordOb W I) (SeedC03.HMat (I × σ))

def Quat.words {C : Sheet} [C.Tensor] {W : C.Ob} {σ : Type} [Finite σ] (w : Quat W σ) :
    Words W (QCol σ) where
  letter x := w.letter.map fun g => (g.mat * (combine (fun _ : Unit => x)).cov.mat).tr
  chart x := (w.chart _).map fun g => (g.mat * (combine x).cov.mat).tr

structure Raw {C : Sheet} [C.Tensor] (W : C.Ob) (σ : Type) extends Quat W σ where
  e : QEuler σ

structure Quat.Law {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.Linear KB]
    {W : C.Ob} {σ : Type} [Finite σ] (w : Quat W σ) : Prop where
  law : w.words.Law
  spectator : w.words.Spectator
  scalars : w.words.Scalars KB
  letter_eq : ∃ e : C.Arr, Arr.On e W (wordOb W Unit) ∧ e.Iso ∧
    (∀ x, w.letter.Reg (ColFrame.one W) x ↔ (w.chart Unit).Reg (ColFrame.one _) (e.map x)) ∧
    (∀ x, w.letter.Reg (ColFrame.one W) x →
      w.letter.deg (ColFrame.one W) x = (w.chart Unit).deg (ColFrame.one _) (e.map x))

/-- Real `EIGood` condition (`C05/EI/Defs.lean`): growth, closed hypograph, symmetry, and
all pure & mixed energy inequalities over `FinFlag` test collections. -/
structure EIGood {C : Sheet} [C.Length] {W : C.Ob} {V : Type} [Fintype V]
    (c : DegChart W (SeedC03.HMat V)) (A : ColFrame W)
    (e : SeedC03.HMat V → SeedC03.HMat V → ℝ) : Prop where
  top : c.Reg A A.total.full
  growth : ∃ K : ℝ, ∀ (F : FinFlag A.total), c.FinReg A F →
    ∀ (X : SeedC03.HMat V), 0 ≤ X →
      (∑ i, F.wt i * ((c.deg A (F.cut i)).mat * X.mat).tr) ≤ K * F.size * X.mat.tr
  closed : ∀ (p : ℕ → C.Cut) (q : ℕ → SeedC03.HMat V) (x : C.Cut) (y : SeedC03.HMat V),
    (∀ n, p n ≤ A.total.full ∧ c.Reg A (p n) ∧ q n ≤ c.deg A (p n)) →
    x ≤ A.total.full →
    Tendsto (fun n => cutDist (p n) x) atTop (𝓝 0) →
    (∀ i j, Tendsto (fun n => q n i j) atTop (𝓝 (y i j))) →
    c.Reg A x ∧ y ≤ c.deg A x
  symm : ∀ X Y : SeedC03.HMat V, e X Y = e Y X
  ineq_pure : ∀ {κ : Type} [Fintype κ] (f : κ → FinFlag A.total),
    (∀ i, c.FinReg A (f i)) →
    ∀ (a b : SeedC03.HMat V) (ca cb : κ → ℝ),
      0 ≤ a → 0 ≤ b → (∀ i, 0 ≤ ca i) → (∀ i, 0 ≤ cb i) →
      let side (X : SeedC03.HMat V) (cx : κ → ℝ) : DegChart W ℝ :=
        c.map fun g => (g.mat * X.mat).tr +
          ∑ i, cx i * (∑ j, (f i).wt j * len ((f i).cut j))
      (side a ca).energy A +
        ((e a b + ∑ i, ca i * (∑ j, (f i).wt j * ((c.deg A ((f i).cut j)).mat * b.mat).tr) +
          ∑ i, cb i * (∑ j, (f i).wt j * ((c.deg A ((f i).cut j)).mat * a.mat).tr) +
          ∑ i, ∑ j, ca i * cb j * (f i).pair (f j) : ℝ) : EReal) ≤
        (side (a + b) (ca + cb)).energy A
  ineq_mixed : ∀ {κ : Type} [Fintype κ] (f : κ → FinFlag A.total),
    (∀ i, c.FinReg A (f i)) →
    ∀ (p q : QCol V) (k : ℝ) (ca cb cz : κ → ℝ),
      (∀ i, 0 ≤ ca i) → (∀ i, 0 ≤ cb i) → (∀ i, cz i ^ 2 ≤ ca i * cb i) →
      let cr (X Y : SeedC03.HMat V) (cx cy : κ → ℝ) (useE : Bool) : ℝ :=
        (if useE then e X Y else 0) +
        (∑ i, cx i * (∑ j, (f i).wt j * ((c.deg A ((f i).cut j)).mat * Y.mat).tr)) +
        (∑ i, cy i * (∑ j, (f i).wt j * ((c.deg A ((f i).cut j)).mat * X.mat).tr)) +
        ∑ i, ∑ j, cx i * cy j * (f i).pair (f j)
      let side (X : SeedC03.HMat V) (cx : κ → ℝ) : DegChart W ℝ :=
        c.map fun g => (g.mat * X.mat).tr +
          ∑ i, cx i * (∑ j, (f i).wt j * len ((f i).cut j))
      (side p.cov ca).energy A +
        ((cr p.cov q.cov ca cb true - k * cr (p * q.adj).herm (q * p.adj).herm cz cz false : ℝ) : EReal) ≤
        (side (p.cov + q.cov) (ca + cb)).energy A

/-- FULL `C11.Raw.Valid` verbatim (`C11/World/Raw.lean:59`). -/
structure Raw.Valid {C : Sheet} [C.Tensor] [C.Length] [C.Complete] [C.Rectangle] [C.Linear KB]
    {W : C.Ob} {σ : Type} [Fintype σ] [DecidableEq σ] (w : Raw W σ) (β : Beta) : Prop
    extends w.toQuat.Law where
  rk : W.rk = 1
  total : w.words.ZeroTotal
  symmetric : w.e.IsSymm
  ei (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (A : ColFrame (wordOb W I)) :
    EIGood (w.chart I) A (fun X Y => β.val * (Nat.card A.I : ℝ) * w.e.word I X Y)

/-! ## 3. `Guard`, `HV`, `Vis`, `Corr`, `WordGrid`, and FULL 15-field `StageA.Valid` -/

structure Guard (C : Sheet) [C.Tensor] where
  Holds {W : C.Ob} {σ : Type} [Fintype σ] [DecidableEq σ] : Raw W σ → Prop

structure Corr (U : Type) where
  val {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] : (I → U) → ℝ

def Corr.on {C : Sheet} [C.Tensor] {W : C.Ob} {U : Type}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (c : Corr U) (p : I → U) (A : ColFrame (wordOb W I)) : ℝ :=
  Nat.card A.I * c.val p

def QEuler.correction {σ : Type} [Finite σ] (e : QEuler σ) : Corr (QCol σ) where
  val {I} _ _ _ p := e.word I (combine p).cov (combine p).cov

structure Vis {C : Sheet} [C.Tensor] (W : C.Ob) where
  mem {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    ColFrame (wordOb W I) → C.Cut → Prop

structure Vis.Valid {C : Sheet} [C.Tensor] {W : C.Ob} {U : Type}
    (v : Vis W) (w : Words W U) : Prop where
  reg {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {p : I → U} {A : ColFrame (wordOb W I)} {x} : (w.chart p).Reg A x → v.mem A x
  le {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : ColFrame (wordOb W I)} {x} : v.mem A x → x ≤ A.total.full
  inf {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : ColFrame (wordOb W I)} {x y} : v.mem A x → v.mem A y → v.mem A (x ⊓ y)
  sup {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : ColFrame (wordOb W I)} {x y} : v.mem A x → v.mem A y → v.mem A (x ⊔ y)

structure HV {C : Sheet} [C.Tensor] (W : C.Ob) (σ : Type) where
  letter : QCol σ → FChain W → EReal
  word {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    (I → QCol σ) → FChain (wordOb W I) → EReal

structure HV.Valid {C : Sheet} [C.Tensor] [C.Length] [C.Complete] [C.Rectangle]
    {W : C.Ob} {σ : Type} [Finite σ] (v : HV W σ) (w : Raw W σ) (β : Beta) : Prop where
  word_nonneg {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → QCol σ) (c) :
    (w.words.chart p).ChainReg (ColFrame.one _) c → 0 ≤ v.word p c
  letter_nonneg (x) (c) :
    (w.words.letter x).ChainReg (ColFrame.one _) c → 0 ≤ v.letter x c
  word_le {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → QCol σ) (c) :
    (w.words.chart p).ChainReg (ColFrame.one _) c →
    (w.words.chart p).withinV (ColFrame.one _) c ≤ v.word p c
  word_zero {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (c) :
    (w.words.chart (fun _ : I => (0 : QCol σ))).ChainReg (ColFrame.one _) c →
    v.word (fun _ : I => (0 : QCol σ)) c = 0
  letter_zero (c) :
    (w.words.letter 0).ChainReg (ColFrame.one _) c → v.letter 0 c = 0
  upper (x) (c) :
    (w.words.letter x).ChainReg (ColFrame.one _) c →
    (β.val : EReal) * v.letter x c ≤
      (w.words.letter x).withinV (ColFrame.one _) c +
        (((1 - β.val) * (w.words.letter x).betweenV (ColFrame.one _) c -
          w.e.word Unit (combine (fun _ : Unit => x)).cov (combine (fun _ : Unit => x)).cov : ℝ) : EReal)

structure Guard.Valid {C : Sheet} [C.Tensor] [C.Length] [C.Complete] [C.Rectangle] [C.Linear KB]
    (G : Guard C) (β : Beta) : Prop where
  hv {W : C.Ob} {σ : Type} [Fintype σ] [DecidableEq σ] {w : Raw W σ} :
    w.Valid β → G.Holds w → ∃ v : HV W σ, v.Valid w β

/-- Grid over `V` indexed by coordinate type `α`, lane type `Λ`, torsion group `Γ` (`C11/Sec/Grid.lean`). -/
structure Grid {C : Sheet} [C.Linear KB] (V : C.Ob) (α Λ Γ : Type) [AddCommGroup Γ] where
  B : (Λ × (α → Γ) → KB) →ₐ[KB] V.End
  σ : (α → Γ) → V.End
  σ_zero : σ 0 = 1
  σ_add (a b) : σ (a + b) = σ a * σ b
  σ_mul_B (a f) : σ a * B f = B (fun w => f (w.1, w.2 - a)) * σ a

def Grid.color {C : Sheet} [C.Linear KB] {V : C.Ob} {α Λ Γ : Type} [AddCommGroup Γ]
    (g : Grid V α Λ Γ) (f : Λ → KB) : V.End := g.B (fun w => f w.1)

def Grid.zone {C : Sheet} [C.Linear KB] {V : C.Ob} {α Λ Γ : Type} [AddCommGroup Γ]
    (g : Grid V α Λ Γ) (f : (α → Γ) → KB) : V.End := g.B (fun w => f w.2)

def Grid.lane {C : Sheet} [C.Linear KB] {V : C.Ob} {α Λ Γ : Type} [AddCommGroup Γ]
    (g : Grid V α Λ Γ) (s : Set Λ) : V.End :=
  letI := Classical.propDecidable
  g.color (s.indicator 1)

def Grid.Integral {C : Sheet} [C.Length] [C.Linear KB] {V : C.Ob} {α Λ Γ : Type} [AddCommGroup Γ]
    (g : Grid V α Λ Γ) (d : DegChart V ℝ) : Prop :=
  (∀ f, d.Integral (ColFrame.one V) (ColFrame.one V) (g.B f).arr) ∧
  (∀ a, d.Integral (ColFrame.one V) (ColFrame.one V) (g.σ a).arr)

def Grid.Reindex {C : Sheet} [C.Linear KB] {V V₁ : C.Ob} {I Λ I₁ Λ₁ Γ : Type} [AddCommGroup Γ]
    (g : Grid V I Λ Γ) (g₁ : Grid V₁ I₁ Λ₁ Γ) (e : I₁ ≃ I) (l : Λ ≃ Λ₁) (f : C.Arr) : Prop :=
  Arr.On f V₁ V ∧ f.Iso ∧
  (∀ a, Arr.comp (g.σ a).arr f = Arr.comp f (g₁.σ (fun i => a (e i))).arr) ∧
  (∀ u, Arr.comp (g.B (fun w => u (l w.1, fun i => w.2 (e i)))).arr f = Arr.comp f (g₁.B u).arr)

def Grid.IsProd {C : Sheet} [C.Tensor] [C.Linear KB] {V V₁ V₂ : C.Ob}
    {I Λ I₁ Λ₁ I₂ Λ₂ Γ : Type} [AddCommGroup Γ]
    (g : Grid V I Λ Γ) (g₁ : Grid V₁ I₁ Λ₁ Γ) (g₂ : Grid V₂ I₂ Λ₂ Γ)
    (e : I₁ ⊕ I₂ ≃ I) (l : Λ ≃ Λ₁ × Λ₂) (f : C.Arr) : Prop :=
  Arr.On f (V₁ * V₂) V ∧ f.Iso ∧
  (∀ a, Arr.comp (g.σ a).arr f =
    Arr.comp f ((g₁.σ (fun i => a (e (.inl i)))).arr * (g₂.σ (fun i => a (e (.inr i)))).arr)) ∧
  (∀ u v, Arr.comp (g.B (fun w =>
      u ((l w.1).1, fun i => w.2 (e (.inl i))) *
      v ((l w.1).2, fun i => w.2 (e (.inr i))))).arr f =
    Arr.comp f ((g₁.B u).arr * (g₂.B v).arr))

structure WordGrid {C : Sheet} [C.Tensor] [C.Linear KB] (W : C.Ob) (α Λ Γ : Type) [AddCommGroup Γ] where
  letter : Grid W α Λ Γ
  word (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Grid (wordOb W I) (I × α) (I → Λ) Γ

structure WordGrid.Valid {C : Sheet} [C.Tensor] [C.Linear KB] {W : C.Ob} {α Λ Γ : Type}
    [AddCommGroup Γ] (g : WordGrid W α Λ Γ) : Prop where
  unary : (g.word Unit).Reindex g.letter (Equiv.punitProd α).symm (Equiv.funUnique Unit Λ) W.id
  rename {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J] (e : J ≃ I) :
    (g.word I).Reindex (g.word J) (Equiv.prodCongr e (Equiv.refl α))
      (Equiv.arrowCongr e (Equiv.refl Λ)).symm (wordRename W e).inv
  split {I J K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J]
      [Fintype K] [DecidableEq K] [Nonempty K] (e : J ⊕ K ≃ I) :
    (g.word I).IsProd (g.word J) (g.word K)
      ((Equiv.sumProdDistrib J K α).symm.trans (Equiv.prodCongr e (Equiv.refl α)))
      ((Equiv.arrowCongr e.symm (Equiv.refl Λ)).trans (Equiv.sumArrowEquivProdArrow J K Λ))
      (wordSplit W e).inv

structure WordGrid.Integral {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB]
    {W : C.Ob} {α Λ Γ U : Type} [AddCommGroup Γ]
    (g : WordGrid W α Λ Γ) (d : Words W U) : Prop where
  letter (x : U) :
    (∀ u, (d.letter x).Integral (ColFrame.one _) (ColFrame.one _) (g.letter.B u).arr) ∧
    (∀ b, (d.letter x).Integral (ColFrame.one _) (ColFrame.one _) (g.letter.σ b).arr)
  word {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (x : I → U) :
    (g.word I).Integral (d.chart x)

def permSlope {I : Type*} [Fintype I] (π : Equiv.Perm I) (x y : I → ℝ) : ℝ :=
  (∑ i, x i * y (π i)) / Real.sqrt (Fintype.card I)

structure LaneData (Λ : Type) (r : ℕ) where
  w : Λ → ℝ
  π : Λ → Equiv.Perm (Fin r)
  centered : Bool

namespace LaneData
variable {Λ : Type} [Fintype Λ] {r : ℕ} (d : LaneData Λ r)
def dot (x y : Λ → ℝ) : ℝ := ∑ i, d.w i * (x i * y i)
def raw (z : Twin r) (i : Λ) : ℝ := permSlope (d.π i) z.1 z.2
def mean (z : Twin r) : ℝ := ∑ i, d.w i * d.raw z i
def c (z : Twin r) (i : Λ) : ℝ := if d.centered then d.raw z i - d.mean z else d.raw z i
def polar (z u : Twin r) (i : Λ) : ℝ := (d.c (z.1, u.2) i + d.c (u.1, z.2) i) / 2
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

def goodWidth {C : Sheet} [C.Length] [C.Complete] [C.Tensor] {Λ : Type} [Fintype Λ]
    {r : ℕ} (P : PermObj C Λ (Fin r)) (K γ : ℝ) (n : ℕ) : Prop :=
  1 ≤ K ∧ 0 < γ ∧ 0 < n ∧ ∀ l : Λ, (P.part l).rk ≤ K * (n : ℝ) ^ (-γ)

structure StageA (C : Sheet) [C.Length] [C.Complete] [C.Tensor] [C.Linear KB] where
  r : ℕ
  n : ℕ
  Λ : Type
  fintype : Fintype Λ
  decEq : DecidableEq Λ
  P : PermObj C Λ (Fin r)
  raw : Raw P.total (Fin r × Bool)
  T : Twin r →ₗ[ℝ] QCol (Fin r × Bool)
  grid : WordGrid P.total ((Fin r × Bool) ⊕ Unit) Λ (Fin r → ℝ)
  F : FinFlag P.total

namespace StageA

variable {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Linear KB] (A : StageA C)

local instance stAFintype : Fintype A.Λ := A.fintype
local instance stADecEq : DecidableEq A.Λ := A.decEq

def lane : LaneData A.Λ A.r where
  w l := (A.P.part l).rk
  π := A.P.π
  centered := true

def tr (F : FinFlag A.P.total) : ℝ :=
  ∑ i, F.wt i *
    ((A.raw.letter.deg (ColFrame.one _) (F.cut i)).mat *
      (∑ z : Fin A.r, ∑ b : Bool, (SeedC03.QMat.unitRow ((), (z, b))).sq).mat).tr

def atCut (F : FinFlag A.P.total) (t : ℝ) : C.Cut :=
  if h : ∃ i : Fin F.m, F.wt i = t then F.cut h.choose else ⊥

/-- FULL 15-field `C11.StageA.Valid` verbatim from `C11/Match/StageA.lean:45`! -/
structure Valid [C.Rectangle] (β : Beta) (K γ ε : ℝ) : Prop where
  lane : A.lane.Valid
  n : 0 < A.n
  raw : A.raw.Valid β
  width : goodWidth A.P K γ A.n
  reg : A.raw.letter.FinReg (ColFrame.one _) A.F
  lane_reg (l : A.Λ) : A.raw.letter.Reg (ColFrame.one _) (A.P.inc l).im
  lane_deg (l : A.Λ) (z : Twin A.r) :
    ((A.raw.letter.deg (ColFrame.one _) (A.P.inc l).im).mat *
      (SeedC03.QMat.of (fun (ij : Unit × (Fin A.r × Bool)) (_ : Unit) =>
        (A.T z) ij.2 ()) ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩).cov.mat).tr =
      A.lane.w l * A.lane.c z l
  euler (z u : Twin A.r) :
    |A.raw.e.word Unit
      (SeedC03.QMat.of (fun (ij : Unit × (Fin A.r × Bool)) (_ : Unit) =>
        (A.T z) ij.2 ()) ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩).cov
      (SeedC03.QMat.of (fun (ij : Unit × (Fin A.r × Bool)) (_ : Unit) =>
        (A.T u) ij.2 ()) ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩).cov
      - A.lane.model β.val z u| ≤ ε * A.lane.errorScale z u
  upper (F : FinFlag A.P.total) : A.raw.letter.FinReg (ColFrame.one _) F →
    A.tr F ≤ ε * F.size
  lower : -(ε * Real.sqrt A.n) ≤ A.tr A.F
  grid : A.grid.Valid
  integral : A.grid.Integral A.raw.words
  grid_lane (l : A.Λ) : (A.grid.letter.lane {l}).arr = Arr.comp (A.P.inc l) (A.P.pr l)
  zone (f : (((Fin A.r × Bool) ⊕ Unit) → (Fin A.r → ℝ)) → KB) (t : ℝ) :
    (A.grid.letter.zone f).arr.map (A.atCut A.F t) ≤ A.atCut A.F t
  shift (a : ((Fin A.r × Bool) ⊕ Unit) → (Fin A.r → ℝ)) (t : ℝ) :
    (A.grid.letter.σ a).arr.map (A.atCut A.F t) ≤ A.atCut A.F t

structure ValidSeq [C.Rectangle] (β : Beta) (l : Filter ℕ) (A : ℕ → StageA C) : Prop where
  large : Tendsto (fun i => (A i).n) l atTop
  valid : ∃ (K γ : ℝ) (ε : ℕ → ℝ), 1 ≤ K ∧ 0 < γ ∧
    Tendsto ε l (𝓝 0) ∧ ∀ i, 0 ≤ ε i ∧ (A i).Valid β K γ (ε i)

end StageA

/-! ## 4. `Realize`, FULL 5-field `Realize.Sim`, `Deg.PrefixDistance`, `Deg.Compare`, `worldGuard` -/

inductive WaveMode (G : QGroup) (ι : Type u) (P : Type)
  | blank
  | V (u : P) (z : ZSeq G ι)
  | H (u : P)

def WaveMode.IsH {G : QGroup} {ι : Type u} {P : Type} : WaveMode G ι P → Prop
  | .V _ _ => False
  | _ => True

def WaveCfgEffective {G : QGroup} {ι : Type u} {P : Type} [Zero P]
    (U : Ultrafilter ι) (t : P → Z G → P) : WaveMode G ι P → P
  | .blank => 0
  | .H p => p
  | .V p z => t p (ZSeq.lim U z)

def WaveCfgProbes {G : QGroup} {ι : Type u} {P I : Type} [Zero P]
    (U : Ultrafilter ι) (t : P → Z G → P) (m : I → WaveMode G ι P) : I → P :=
  fun i => WaveCfgEffective U t (m i)

structure Realize {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W T D : Coh} [W.Strict] [T.Core] [D.Core]
    (G : QGroup) (F : W.Strong T) (L : Joint U T D) (P : Type) where
  blank : Diag.Pack F L
  H : P → Diag.Pack F L
  V : P → ZSeq G ι → D.C.Ob

namespace Realize

variable {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W T D : Coh} [W.Strict] [T.Core] [D.Core] {G : QGroup}
  {F : W.Strong T} {L : Joint U T D} {P : Type} (r : Realize G F L P)

def obj : WaveMode G ι P → D.C.Ob
  | .blank => r.blank.tgt
  | .H p => (r.H p).tgt
  | .V p z => r.V p z

def pack : WaveMode G ι P → Diag.Pack F L
  | .H p => r.H p
  | .blank => r.blank
  | .V _ _ => r.blank

def wordObj {I : Type} [Fintype I] (m : I → WaveMode G ι P) : D.C.Ob :=
  finTen Finset.univ fun i => r.obj (m i)

def isWordPack {I : Type} [Fintype I] (m : I → WaveMode G ι P) (Q : Diag.Pack F L) : Prop :=
  Q.tgt = r.wordObj m ∧ (∀ i, (m i).IsH → Q.NL)

def ampObj {X : D.G.Ob} {I : Type} [Fintype I] (_A : ColFrame (wordOb X I))
    (m : I → WaveMode G ι P) : D.C.Ob :=
  r.wordObj m

def Out {X : D.G.Ob} {I : Type} [Fintype I] (_A : ColFrame (wordOb X I)) (x : D.G.Cut) : Prop :=
  ∃ Q : Diag.Pack F L, r.isWordPack (fun _ : I => WaveMode.blank) Q ∧ Q.Wit x

def horizontal {X : D.G.Ob} {I : Type} [Fintype I] (A : ColFrame (wordOb X I))
    (m : I → WaveMode G ι P) : Deg D.G.Cut ℝ :=
  D.D (r.ampObj A m)

def Valid (X : D.G.Ob) : Prop :=
  r.blank.NL ∧ ∀ m : WaveMode G ι P, D.Bundle (r.obj m) ∧ D.η.ob (r.obj m) = X

def PrefixDistance (H V : Deg D.G.Cut ℝ) (vis out : D.G.Cut → Prop) (a b : D.G.Cut) : Prop :=
  ∀ (t : ℝ),
    let P := (H.restrict (· ∈ Icc a b)).lo t
    let Q := (V.restrict (· ∈ Icc a b)).lo t
    ∀ C ∈ Icc a b, out C → ∀ ε : ℝ, 0 < ε →
      ∃ Z ∈ Icc a b, vis Z ∧ cutDist P Z ≤ cutDist P C + cutDist Q C + ε

def PrefixCall (d h v : Deg D.G.Cut ℝ) (out : D.G.Cut → Prop) : Prop :=
  ∀ {a b : D.G.Cut}, d.Reg a → d.Reg b → a ≤ b →
    let S := (· ∈ Icc a b)
    let H := h.restrict S
    let V := v.restrict S
    ∀ {t : ℝ}, H.lo t = H.hi t → V.lo t = V.hi t →
    ∀ {x : D.G.Cut}, H.Opt t x → V.Opt t x → out x →
      (d.restrict S).H t = H.H t

def degFinReg {C : Sheet} {X : C.Ob} (d : Deg C.Cut ℝ) (F : FinFlag X) : Prop :=
  ∀ i, d.Reg (F.cut i)

def degFd {C : Sheet} [C.Length] {X : C.Ob} (d : Deg C.Cut ℝ) (F : FinFlag X) : ℝ :=
  ∑ i, F.wt i * d.deg (F.cut i)

def DegCompare {C : Sheet} [C.Length] {X : C.Ob} (d h : Deg C.Cut ℝ) (vis : Set C.Cut) (β c : ℝ) : Prop :=
  ∀ {A T H : FinFlag X}, degFinReg d A → (∀ i, T.cut i ∈ vis) → degFinReg h H →
    ∀ {t ε : ℝ}, 0 < t → t < 1 → 0 < ε →
      ∃ Q : FinFlag X, degFinReg d Q ∧
        t * degFd d A + t * c + degFd h H - H.dist T ^ 2 / (4 * β * t) -
          A.dist T ^ 2 / (2 * (1 - t)) - ε ≤
        (1 + t) * (degFd d Q - Q.size ^ 2 / 2)

structure Prefixes {X : D.G.Ob} (w : Words X P) (v : Vis X) : Prop where
  prefixDistance {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → P) (A : ColFrame (wordOb X I)) {a b : D.G.Cut} :
    (w.chart p).Reg A a → (w.chart p).Reg A b → a ≤ b →
    PrefixDistance (r.horizontal A (fun i => .H (p i))) (r.horizontal A (fun i => .V (p i) (ZSeq.const 1)))
      (v.mem A) (r.Out A) a b

structure Agrees [Zero P] {X : D.G.Ob} (w : Words X P) (t : P → Z G → P) : Prop where
  reg {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : ColFrame (wordOb X I)) (m : I → WaveMode G ι P) {x} :
    (w.chart (WaveCfgProbes U t m)).Reg A x → (r.horizontal A m).Reg x
  eq {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : ColFrame (wordOb X I)) (m : I → WaveMode G ι P) {x} :
    (w.chart (WaveCfgProbes U t m)).Reg A x →
      (w.chart (WaveCfgProbes U t m)).deg A x = (r.horizontal A m).deg x
  wit {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : ColFrame (wordOb X I)) (m : I → WaveMode G ι P) {x} :
    (∀ i, (m i).IsH) → (w.chart (WaveCfgProbes U t m)).Reg A x →
      ∃ Q : Diag.Pack F L, r.isWordPack m Q ∧ Q.Wit x

structure Final [Zero P] {X : D.G.Ob} (w : Words X P) (t : P → Z G → P) : Prop where
  valid : r.Valid X
  agrees : r.Agrees w t
  neutral (m : WaveMode G ι P) : D.Neutral (r.obj m)
  prefixCall {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → P) (A : ColFrame (wordOb X I)) :
    PrefixCall ((w.chart p).D A) (r.horizontal A (fun i => .H (p i)))
      (r.horizontal A (fun i => .V (p i) (ZSeq.const 1))) (r.Out A)

structure Compared [Zero P] {X : D.G.Ob} (w : Words X P) (t : P → Z G → P)
    (β : ℝ) (c : Corr P) (v : Vis X) : Prop where
  cmp {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : ColFrame (wordOb X I)) (m : I → WaveMode G ι P) :
    let d : Deg D.G.Cut ℝ :=
      ⟨(w.chart (WaveCfgProbes U t m)).Reg A, (w.chart (WaveCfgProbes U t m)).deg A⟩
    DegCompare (X := A.total) d (r.horizontal A m) {x | v.mem A x} β (c.on (WaveCfgProbes U t m) A)

/-- FULL 5-field `Realize.Sim` verbatim from `C11/World/Sim.lean:94`! -/
structure Sim [Zero P] {X : D.G.Ob} (w : Words X P) (t : P → Z G → P)
    (β : ℝ) (c : Corr P) (v : Vis X) : Prop where
  valid : r.Valid X
  vis : v.Valid w
  agrees : r.Agrees w t
  prefixes : r.Prefixes w v
  compared : r.Compared w t β c v

end Realize

def Realize.Ready {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W T D : Coh} [W.Here] [T.Core] [D.Core] {G : QGroup}
    {F : W.Strong T} {L : Joint U T D} {P : Type}
    (r : Realize G F L P) {Φ : CoreAction W G} (M : Diag.Rig F L Φ) : Prop :=
  ∀ p : P, ∃ c : ι → ℝ, M.Ready c r.blank (r.V p)

def Realize.Padded {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W T D : Coh} [W.Here] [T.Core] [D.Core] {G : QGroup}
    {F : W.Strong T} {L : Joint U T D} {P : Type}
    (r : Realize G F L P) {Φ : CoreAction W G} (M : Diag.Rig F L Φ) (X : D.G.Ob)
    (reg : ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
      ColFrame (wordOb X I) → D.G.Cut → Prop) : Prop :=
  r.Ready M ∧ ∀ p : P, ∃ Q : Diag.Pack F L, Q.base = X ∧ Q.NL ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A : ColFrame (wordOb X I)) (x),
      reg I A x → Q.Wit x

/-- FULL `Diag.Rig.worldGuard` verbatim (`C11/World/RigGuard.lean:25`). -/
def worldGuard {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W T D : Coh} [W.Here] [T.Core] [D.Core]
    {G : QGroup} {Φ : CoreAction W G} {F : W.Strong T} {L : Joint U T D}
    (M : Diag.Rig F L Φ) (β : Beta) : Guard D.G where
  Holds {X σ} _ _ w :=
    ∃ (r : Realize G F L (QCol σ)) (v : Vis X),
      r.Sim w.words quatTranslate β.val w.e.correction v ∧ r.Ready M

end C11

/-! ## 5. Faithful `C10.Spine` verbatim (`C10/Spine.lean`) -/

namespace C10

class Spine [UPTheory] : Prop where
  realize
      {W V : Coh} [W.Here] [W.Scaled] [V.Here] [W.Linear KB] [V.Linear KB]
      (hp : HasPerm (cohN W))
      {Uj : Ultrafilter ℕ} [FreeUl Uj]
      {J : Joint Uj W V} [Shifted J]
      (δ : J.Const) [δ.toMap.Here] [δ.toMap.Linear KB]
      {G : QGroup} (hG : G.Full) {a : ℕ} (r : Room W G a)
      (hg : r.Good) [CoreOptimal r.Φ] :
    ∃ (ι : Type 1) (U : Ultrafilter ι), FreeUl U ∧
    ∃ (D : Coh) (_ : D.Here) (_ : D.Linear KB),
    ∃ (L : Joint U V D), Shifted L ∧ L.Linear KB ∧
    ∃ (M : Diag.Rig δ.toStrong L r.Φ) (β : Beta) (A : ℕ → C11.StageA D.G),
      β.val = (a : ℝ)⁻¹ ∧ C11.StageA.ValidSeq β atTop A ∧
      ∀ n, (C11.worldGuard M β).Holds (A n).raw

end C10

end Conjectures.Bsd.PatchC09C13Faithful
