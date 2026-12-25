import Mathlib
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P05_C10C11World

/-!
Faithful `C11` Sample/Pi/Plane/Step/GradeStep/OpStep/StageE/Palette and
`C11.{Installer, GuardService, AtoB, BToC, GradeStepTheorem, OpStepTheorem, CToE,
PaletteProvider, FerryBridge, Stage}` mirroring
`OAI/NumberTheory/BSD/RADCOM/C11/{Stage,Spine,Installer,BToC,CToE}.lean`,
`C11/World/{GuardService,Step}.lean`, `C11/Cal/Stage.lean`,
`C11/Palette/Provider.lean`, and `C12/Calibration/Base.lean` verbatim.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.PatchC09C13Faithful

open Filter Set Topology
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedC07 (QGroup Z)
open Conjectures.Bsd.SeedC08 (CoreAction PadSupply)
open Conjectures.Bsd.SeedC10C13 (Beta)
open Conjectures.Bsd.SeedEcTower (Tower)
open Conjectures.Bsd.TowerUnified (Pen)
open Conjectures.Bsd.RadcomMegaC07C08 (FreeUl)
open Conjectures.Bsd.RadcomMegaC07C08.UPP (upSheet)

universe u

namespace C12

/-! ## 1. `Rot`, `FrameSet`, `Setting`, `CalBase` (`C12/FrameSet.lean`, `C12/Calibration/Base.lean`) -/

abbrev Rot (a : ℕ) := {U : SeedC03.QMat (Fin a) (Fin a) // U ∈ unitary (SeedC03.QMat (Fin a) (Fin a))}

structure FrameSet (a : ℕ) (I : Type) [Finite I] where
  carrier : Set (SeedC03.QMat (Fin a) I)
  compact : IsCompact ((fun (A : SeedC03.QMat (Fin a) I) (p : Fin a × I) => A p.1 p.2) '' carrier)
  nonempty : carrier.Nonempty

abbrev FrameSet.Val {a : ℕ} {I : Type} [Finite I] (S : FrameSet a I) := S.carrier
abbrev FrameSet.PairVal {a : ℕ} {I : Type} [Finite I] (S : FrameSet a I) :=
  (S.Val × S.Val) × Rot a

inductive Setting (Z' : Type*) where
  | hor (q : ℍˣ)
  | vert (q : ℍˣ) (t : Z')

def Setting.val {Z' : Type*} (s : Z' → ℍ) : Setting Z' → ℍ
  | .hor q => q.val
  | .vert q t => q.val * s t

structure CalBase (T : Tower) (J : Coh) (a : ℕ) (I : Type) [Fintype I] (Z' : Type*) where
  v : I → QCol (Fin a)
  F : I → Setting Z' → Pen T J.C
  B : J.G.Ob
  N : J.C.Ob
  S : FrameSet a I
  prefix_ok : (J.G.Cut → Prop) → Prop

namespace CalBase

variable {T : Tower} {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Core] [D.Core] {G : QGroup} {Φ : CoreAction W G}
  {f : W.Strong V} {L : Joint U V D} {a : ℕ} {I : Type} [Fintype I]

structure Good (c : CalBase T D a I (ZSeq G ι)) (s : ZSeq G ι → ℍ) : Prop where
  gen : D.η.ob c.N = c.B
  neutral : D.Neutral c.N
  pos : 0 < c.B.rk
  basis : Function.Bijective fun x : I → ℝ => ∑ i, x i • c.v i
  supp (i ρ) : (c.F i ρ).supp = {1}
  dom (i ρ) : (c.F i ρ).dom = {u | u.Width {1}}
  rk (i ρ) : ∀ {u}, u ∈ (c.F i ρ).dom → D.r ((c.F i ρ).obj u) = 1
  neutral_zero (i ρ) : D.Neutral ((c.F i ρ).obj 0)
  unary (i ρ) : D.d ((c.F i ρ).obj (SeedEcTower.HMat.diagId {1})) =
    ‖(SeedC03.QMat.of (fun (j : Fin a) (_ : Unit) => (c.v i) j () * Setting.val s ρ)
      ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩).cov.mat.tr‖

structure Packs (c : CalBase T D a I (ZSeq G ι)) (f : W.Strong V) (L : Joint U V D) where
  P : Diag.Pack f L
  H : I → ℍˣ → SeedEcTower.HMat ℕ → Diag.Pack f L
  shift : ℍˣ → ι → ℝ

structure Packs.Valid {c : CalBase T D a I (ZSeq G ι)} (p : c.Packs f L) (M : Diag.Rig f L Φ) : Prop where
  nl : p.P.NL
  tgt : p.P.tgt = c.N
  tgt_hor (i q l) : l ∈ (c.F i (.hor q)).dom → (p.H i q l).tgt = (c.F i (.hor q)).obj l
  map_hor (i q l m) {s} : l ∈ (c.F i (.hor q)).dom → m ∈ (c.F i (.hor q)).dom → s ∈ T.H (m - l) →
    (p.H i q l).Graph (p.H i q m) (D.η.arr ((c.F i (.hor q)).map l m s))
  ready (i q l) : l ∈ (c.F i (.hor q)).dom →
    M.Ready (p.shift q) p.P fun z => (c.F i (.vert q z)).obj l
  map_vert (i q l m) {s} : l ∈ (c.F i (.hor q)).dom → m ∈ (c.F i (.hor q)).dom → s ∈ T.H (m - l) →
    ∃ g, p.P.Graph p.P g ∧ ∀ z, D.η.arr ((c.F i (.vert q z)).map l m s) = g

structure Valid [D.C.Linear SeedC03.KB] (c : CalBase T D a I (ZSeq G ι)) (M : Diag.Rig f L Φ) : Prop where
  good : c.Good (fun z => zS (ZSeq.lim U z))
  witnesses : ∃ p : c.Packs f L, p.Valid M ∧ c.prefix_ok p.P.Wit

end CalBase

end C12

namespace C11

local instance instZeroPProbe : Zero PProbe := ⟨PProbe.zero⟩

/-! ## 2. `Sample`, `PiData`, `Plane`, `Step`, `GradeStep`, `OpStep`, `StageE`, `Palette` -/

abbrev GBin := Matrix (Fin 2) (Fin 2) ℝ
abbrev TBin := Matrix (Fin 2) (Fin 2) ℤ
abbrev GVal := GBin × TBin

structure Plane {C : Sheet} [C.Tensor] (β : Beta) (X : C.Ob) where
  letter : DegChart X ((Unit → UQuat) → Matrix (Unit × Fin 2) (Unit × Fin 2) ℝ)
  chart (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    DegChart (wordOb X I) ((I → UQuat) → Matrix (I × Fin 2) (I × Fin 2) ℝ)

def Plane.words {C : Sheet} [C.Tensor] {β : Beta} {X : C.Ob} (w : Plane β X) : Words X PProbe where
  letter p := w.letter.map fun g =>
    let x : Unit × Fin 2 → ℝ := fun ij => p.x ij.2
    ∑ i, ∑ j, x i * g (fun _ => p.q) i j * x j
  chart p := (w.chart _).map fun g =>
    let x : _ × Fin 2 → ℝ := fun ij => (p ij.1).x ij.2
    ∑ i, ∑ j, x i * g (fun k => (p k).q) i j * x j

structure Plane.Valid {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.Linear SeedC03.KB]
    {β : Beta} {X : C.Ob} (w : Plane β X) : Prop where
  beta_pos : 0 < β.val
  law : w.words.Law
  spectator : w.words.Spectator
  scalars : w.words.Scalars SeedC03.KB
  total : w.words.ZeroTotal

def Plane.Compatible {C : Sheet} [C.Tensor] {β : Beta} {X : C.Ob} (w : Plane β X) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : ColFrame (wordOb X I)} {x : C.Cut}, (w.chart I).Reg A x →
      ∃ H : SeedC03.HMat (I × Fin 2), ∀ (q : I → UQuat) (v : I × Fin 2 → ℝ),
        ∑ i, ∑ j, v i * (w.chart I).deg A x q i j * v j =
          (H.mat * (SeedC03.QMat.of (fun (ij : I × Fin 2) (_ : Unit) => v ij • (q ij.1).1)
            ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩).cov.mat).tr

structure Sample (C : Sheet) [C.Tensor] (β : Beta) where
  W : C.Ob
  σ : Type
  fintype : Fintype σ
  decEq : DecidableEq σ
  raw : letI := fintype; Raw W σ
  plane : Plane β W
  unc : Plane β W
  cen : Plane β W
  fil : FChain W

structure Sample.Valid {C : Sheet} [C.Tensor] [C.Length] [C.Complete] [C.Rectangle] [C.Linear SeedC03.KB]
    {β : Beta} (s : Sample C β) : Prop where
  raw : letI := s.fintype; letI := s.decEq; s.raw.Valid β
  unc_valid : s.unc.Valid
  cen_valid : s.cen.Valid
  fil_mono : ∀ i : Fin s.fil.k, s.fil.cut i.castSucc ≤ s.fil.cut i.succ

structure Sample.ValidSeq {C : Sheet} [C.Tensor] [C.Length] [C.Complete] [C.Rectangle] [C.Linear SeedC03.KB]
    {β : Beta} (u : Ultrafilter ℕ) (S : Finset TBin) (s : ℕ → Sample C β) : Prop where
  nonempty : S.Nonempty
  valid : ∀ᶠ i in (u : Filter ℕ), (s i).Valid

structure PiData {C : Sheet} (W : C.Ob) where
  cut : C.Cut
  le : cut ≤ W.full

structure PiData.ValidSeq {C : Sheet} [C.Tensor] [C.Length] [C.Complete] [C.Rectangle] [C.Linear SeedC03.KB]
    {β : Beta} (u : Ultrafilter ℕ) (S : Finset TBin) (s : ℕ → Sample C β)
    (P : (i : ℕ) → PiData (s i).W) : Prop where
  valid : ∀ᶠ i in (u : Filter ℕ), (P i).cut ≤ (s i).W.full

structure Step {u : Ultrafilter ℕ} [UPTheory] {C D : Sheet}
    [C.Length] [C.Tensor] [D.Tensor]
    (f : (upSheet u (fun _ => C)).Map D) (β : Beta) where
  l : Limit.UPLink f
  unc : Plane β l.tgt
  cen : Plane β l.tgt

structure Step.Valid {u : Ultrafilter ℕ} [UPTheory] {C D : Sheet}
    [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.Linear SeedC03.KB]
    [D.Length] [D.Tensor] [D.Rectangle] [D.Linear SeedC03.KB] [D.Linear ℂ]
    {f : (upSheet u (fun _ => C)).Map D} {β : Beta}
    (w : Step f β) (s : ℕ → Sample C β) : Prop where
  src : w.l.src = fun i => (s i).W
  unc : w.unc.Valid
  cen : w.cen.Valid
  unc_compat : w.unc.Compatible
  cen_compat : w.cen.Compatible
  scalars_unc : w.unc.words.Scalars ℂ
  scalars_cen : w.cen.words.Scalars ℂ

structure SheetLabel {C : Sheet} [C.Linear SeedC03.KB] (X : C.Ob) (α : Type) where
  proj : Set α → X.End
  proj_empty : proj ∅ = 0
  proj_univ : proj Set.univ = 1
  proj_inter (s t) : proj (s ∩ t) = proj s * proj t

structure CoupledPlane {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.Linear SeedC03.KB]
    {β : Beta} (S : Finset TBin) {X : C.Ob} (cen unc : Plane β X)
    (L : SheetLabel X (Multiplicative TBin)) : Prop where
  cen_valid : cen.Valid
  unc_valid : unc.Valid
  cen_compat : cen.Compatible
  unc_compat : unc.Compatible
  nonempty : S.Nonempty
  comm_cen (s : Set (Multiplicative TBin)) :
    ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → PProbe)
      (A : ColFrame (wordOb X I)) (x),
      (cen.words.chart p).Reg A x → (cen.words.chart p).Reg A ((L.proj s).arr.map x)

structure GradeStep {u : Ultrafilter ℕ} [UPTheory] {C D : Sheet}
    [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.Linear SeedC03.KB]
    [D.Length] [D.Tensor] [D.Rectangle] [D.Linear SeedC03.KB]
    {f : (upSheet u (fun _ => C)).Map D} {β : Beta}
    (S : Finset TBin) [Nonempty S] (s : ℕ → Sample C β)
    (w : Step f β) (L : SheetLabel w.l.tgt (Multiplicative TBin)) : Prop where
  coupled : CoupledPlane S w.cen w.unc L

structure WordOps {C : Sheet} [C.Tensor] (X : C.Ob) where
  point (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : C.Cut
  op (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : (wordOb X I).End

structure WordOps.Rich {C : Sheet} [C.Tensor] [C.Length] {X : C.Ob}
    (Q : WordOps X) (w : Words X PProbe) : Prop where
  point_le (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : Q.point I ≤ X.full
  op_reg (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p : I → PProbe)
      (A : ColFrame (wordOb X I)) (x) :
    (w.chart p).Reg A x → (w.chart p).Reg A ((Q.op I).arr.map x)
  op_idemp (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Q.op I * Q.op I = Q.op I

structure Assign {u : Ultrafilter ℕ} [UPTheory] {C D : Sheet}
    [C.Length] [C.Tensor] [D.Tensor]
    {f : (upSheet u (fun _ => C)).Map D} {β : Beta}
    (s : ℕ → Sample C β) (w : Step f β) where
  letter : D.Cut
  word (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : D.Cut

structure OpStep {u : Ultrafilter ℕ} [UPTheory] {C D : Sheet}
    [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.Linear SeedC03.KB]
    [D.Length] [D.Tensor] [D.Rectangle] [D.Linear SeedC03.KB]
    {f : (upSheet u (fun _ => C)).Map D} {β : Beta}
    (S : Finset TBin) [Nonempty S] (s : ℕ → Sample C β)
    (w : Step f β) (L : SheetLabel w.l.tgt (Multiplicative TBin))
    (A : Assign s w) (P : ∀ n, WordOps (s n).W) (Q : WordOps w.l.tgt) : Prop where
  rich : Q.Rich w.cen.words
  letter_le : A.letter ≤ w.l.tgt.full
  word_le (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : A.word I ≤ (wordOb w.l.tgt I).full
  consistent (n) : (P n).point Unit ≤ (s n).W.full
  stage_rich (n) : (P n).Rich (s n).cen.words

structure StageE {C : Sheet} [C.Tensor] (X : C.Ob) (a : ℕ)
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] where
  S : C12.FrameSet a I
  base : C.Cut
  frameMap : SeedC03.QMat (Fin a) I → C.Cut

structure StageE.Valid {C : Sheet} [C.Tensor] [C.Length] {X : C.Ob} {a : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (e : StageE X a I) (w : Words X PProbe) (P : WordOps X) : Prop where
  nonempty : e.S.carrier.Nonempty
  rich : P.Rich w
  base_le : e.base ≤ X.full
  frame_le (M : SeedC03.QMat (Fin a) I) : M ∈ e.S.carrier → e.frameMap M ≤ X.full
  card_eq : Fintype.card I = 4 * a

structure PairBox {C : Sheet} [C.Tensor] {β : Beta} {X : C.Ob}
    (w : Plane β X) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] where
  carrier : C.Cut
  le : carrier ≤ X.full
  unaryCut : C.Cut
  pairCut : C.Cut

structure Plane.BoxLaws {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.Linear SeedC03.KB]
    {β : Beta} {X : C.Ob} (w : Plane β X) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (b : PairBox w I) : Prop where
  valid : w.Valid
  carrier_le : b.carrier ≤ X.full
  carrier_pos : 0 < len b.carrier
  unary_le : b.unaryCut ≤ b.carrier
  pair_le : b.pairCut ≤ b.carrier

structure Palette {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core]
    (G : QGroup) (F : W.Strong V) (L : Joint U V D)
    {β : Beta} {X : D.G.Ob} (w : Plane β X)
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] where
  unary : ℍ → D.C.Ob
  pair : ℍ → ℍ → D.C.Ob

structure Palette.Valid {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core] [D.G.Linear SeedC03.KB] {G : QGroup} {Φ : CoreAction W G}
    {F : W.Strong V} {L : Joint U V D} {β : Beta} {X : D.G.Ob} {w : Plane β X}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Palette G F L w I) (M : Diag.Rig F L Φ) (b : PairBox w I) : Prop where
  box : w.BoxLaws b
  unary_bundle (q : ℍ) : D.Bundle (p.unary q)
  pair_bundle (q r : ℍ) : D.Bundle (p.pair q r)
  unary_eta (q : ℍ) : D.η.ob (p.unary q) = X
  pair_eta (q r : ℍ) : D.η.ob (p.pair q r) = X
  unary_ready (q : ℍ) : ∃ (P : Diag.Pack F L) (c : ι → ℝ), P.base = X ∧ M.Ready c P (fun _ => p.unary q)

def Palette.Neutral {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {β : Beta} {X : D.G.Ob} {w : Plane β X}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Palette G F L w I) : Prop :=
  ∀ q : ℍ, D.Neutral (p.unary q)

/-! ## 3. `C11` Provider Classes and `C11.Stage` (`C11/{Stage,Spine,Installer,BToC,CToE,...}.lean`) -/

class Installer : Prop where
  install [UPTheory] {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] [V.Linear SeedC03.KB] [D.Linear SeedC03.KB]
    {G : QGroup} {F : W.Strong V} {Φ : CoreAction W G}
    {L : Joint U V D} [Shifted L] (hl : L.Linear SeedC03.KB)
    (rig : Diag.Rig F L Φ) (u : Ultrafilter ℕ) [FreeUl u] :
    FreeUl (fubiniOn u (fun _ => U) Prod.mk) ∧
    ∃ (D' : Coh) (_ : D'.Here) (_ : D'.Linear SeedC03.KB) (_ : D'.Linear ℂ)
      (M : Joint u D D')
      (N : Joint (fubiniOn u (fun _ => U) Prod.mk) V D')
      (ν : Flatten Prod.mk (fun _ => V) (fun _ => L) M N)
      (R : ScalarReps u SeedC03.KB ℂ) (rig' : Diag.Rig F N Φ),
      Shifted M ∧ M.Linear SeedC03.KB ∧ R.Compatible M.g ∧
      Shifted N ∧ N.Linear SeedC03.KB ∧ Diag.RigFlat ν (fun _ => rig) rig'

class GuardService : Prop where
  worldGuard_valid [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] [D.G.Linear SeedC03.KB]
    {G : QGroup} {Φ : CoreAction W G} [CoreOptimal Φ]
    {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L]
    (M : Diag.Rig F L Φ) (β : Beta) :
    (worldGuard M β).Valid β

class AtoB : Prop where
  produce {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle]
      [C.Length] [C.ProductLength] [C.Complete] [C.Linear SeedC03.KB]
      {β : Beta} {u : Ultrafilter ℕ} {G : Guard C} {A : ℕ → StageA C} :
    (u : Filter ℕ) ≤ atTop → G.Valid β →
    StageA.ValidSeq β u A → (∀ i, G.Holds (A i).raw) →
    ∃ (S : Finset TBin) (s : ℕ → Sample C β) (P : (i : ℕ) → PiData (s i).W),
      Nonempty S ∧ Sample.ValidSeq u S s ∧
      (∀ i, letI := (s i).fintype; letI := (s i).decEq; G.Holds (s i).raw) ∧
      PiData.ValidSeq u S s P

class BToC : Prop where
  exists_step [UPTheory] {G : QGroup} (hG : G.Full)
    {W T D D' : Coh} [W.Here] [T.Here] [D.Here] [D'.Here]
    [W.Linear SeedC03.KB] [T.Linear SeedC03.KB] [D.Linear SeedC03.KB] [D'.Linear SeedC03.KB] [D'.G.Linear ℂ]
    {Φ : CoreAction W G} [CoreOptimal Φ] (hpad : PadSupply Φ)
    {F : W.Strong T} [F.Here] {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {L : Joint U T D} [Shifted L] (hl : L.Linear SeedC03.KB) {R : Diag.Rig F L Φ}
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {M : Joint u D D'} [Shifted M] (hm : M.Linear SeedC03.KB)
    {reps : ScalarReps u SeedC03.KB ℂ} (hr : reps.Compatible M.g)
    {N : Joint (fubiniOn u (fun _ => U) Prod.mk) T D'}
    [Shifted N] (hn : N.Linear SeedC03.KB) {R' : Diag.Rig F N Φ}
    {ν : Flatten Prod.mk (fun _ => T) (fun _ => L) M N}
    (hf : Diag.RigFlat ν (fun _ => R) R')
    {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample D.G β}
    (hs : Sample.ValidSeq u S s)
    (hg : ∀ i, letI := (s i).fintype; letI := (s i).decEq; (worldGuard R β).Holds (s i).raw) :
    ∃ w : Step M.g β, w.Valid s ∧
      ∃ r : Realize G F N PProbe,
        r.Final w.cen.words PProbe.translate ∧
        r.Padded R' w.l.tgt (fun I _ _ _ A x => (w.cen.chart I).Reg A x)

class GradeStepTheorem : Prop where
  exists_label [UPTheory] {u : Ultrafilter ℕ} {C D : Sheet}
    [C.Ab] [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Linear SeedC03.KB]
    [D.Ab] [D.Length] [D.Complete] [D.Tensor] [D.Rectangle] [D.Linear SeedC03.KB] [D.Linear ℂ]
    {f : (upSheet u (fun _ => C)).Map D} {β : Beta}
    {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β} {w : Step f β} :
    (u : Filter ℕ) ≤ atTop → Sample.ValidSeq u S s → w.Valid s →
    ∃ L : SheetLabel w.l.tgt (Multiplicative TBin), GradeStep S s w L

class OpStepTheorem : Prop where
  exists_op [UPTheory] {u : Ultrafilter ℕ} {C D : Sheet}
    [C.Ab] [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Linear SeedC03.KB]
    [D.Ab] [D.Length] [D.Complete] [D.Tensor] [D.Rectangle] [D.Linear SeedC03.KB] [D.Linear ℂ]
    {f : (upSheet u (fun _ => C)).Map D} {β : Beta}
    {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β} {w : Step f β}
    {P : (i : ℕ) → PiData (s i).W} {L : SheetLabel w.l.tgt (Multiplicative TBin)} :
    (u : Filter ℕ) ≤ atTop → Sample.ValidSeq u S s → w.Valid s →
    PiData.ValidSeq u S s P → GradeStep S s w L →
    ∃ (A : Assign s w) (p : ∀ n, WordOps (s n).W) (Q : WordOps w.l.tgt),
      OpStep S s w L A p Q

class CToE : Prop where
  exists_frames [UPTheory] {u : Ultrafilter ℕ} {C D : Sheet}
    [C.Ab] [C.Length] [C.Complete] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Linear SeedC03.KB]
    [D.Ab] [D.Length] [D.Complete] [D.Tensor] [D.Rectangle] [D.Linear SeedC03.KB] [D.Linear ℂ]
    {f : (upSheet u (fun _ => C)).Map D} {β : Beta}
    {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β} {w : Step f β}
    {L : SheetLabel w.l.tgt (Multiplicative TBin)}
    {A : Assign s w} {p : ∀ n, WordOps (s n).W} {Q : WordOps w.l.tgt}
    {a : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    (u : Filter ℕ) ≤ atTop → Sample.ValidSeq u S s → w.Valid s →
    GradeStep S s w L → OpStep S s w L A p Q →
    0 < a → β.val = (a : ℝ)⁻¹ → Fintype.card I = 4 * a →
    ∃ e : StageE w.l.tgt a I, e.Valid w.cen.words Q

class PaletteProvider : Prop where
  palette [UPTheory] {W V D : Coh} [W.Here] [V.Here] [D.Here] [D.Linear SeedC03.KB]
    {Uj : Ultrafilter ℕ} [FreeUl Uj] {J : Joint Uj W V} {δ : J.Const} [δ.toMap.Here]
    {ι : Type 1} {U : Ultrafilter ι} [FreeUl U] {L : Joint U V D} [Shifted L]
    {G : QGroup} {Φ : CoreAction W G} [CoreOptimal Φ]
    {M : Diag.Rig δ.toStrong L Φ} {β : Beta} {X : D.G.Ob} {w : Plane β X}
    {r : Realize G δ.toStrong L PProbe} :
    w.Valid → r.Final w.words PProbe.translate →
    r.Padded M X (fun I _ _ _ A x => (w.chart I).Reg A x) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
    ∃ (b : PairBox w I) (p : Palette G δ.toStrong L w I),
      p.Valid M b ∧ p.Neutral

class FerryBridge : Prop where
  realize [UPTheory] (T : Tower) [T.Laws]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] [D.Linear SeedC03.KB]
    {Uj : Ultrafilter ℕ} [FreeUl Uj] {J : Joint Uj W V} {δ : J.Const} [δ.toMap.Here]
    {ι : Type 1} {U : Ultrafilter ι} [FreeUl U] {L : Joint U V D} [Shifted L]
    {G : QGroup} {Φ : CoreAction W G} [CoreOptimal Φ]
    {M : Diag.Rig δ.toStrong L Φ} {β : Beta} {X : D.G.Ob} {w : Plane β X}
    {Q : WordOps X} {a : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {e : StageE X a I} {b : PairBox w I} {p : Palette G δ.toStrong L w I} :
    Q.Rich w.words → e.Valid w.words Q → p.Valid M b → p.Neutral →
    ∃ c : C12.CalBase T D a I (ZSeq G ι), c.Valid M

/-- FULL `C11.Stage` verbatim (`C11/Stage.lean:15`). -/
class Stage : Prop where
  realize [UPTheory] (T : Tower) [T.Laws]
    {G : QGroup} (hG : G.Full)
    {W V D : Coh} [W.Here] [V.Here] [D.Here]
    [W.Linear SeedC03.KB] [V.Linear SeedC03.KB] [D.Linear SeedC03.KB]
    {Φ : CoreAction W G} [CoreOptimal Φ] (hs : PadSupply Φ)
    {Uj : Ultrafilter ℕ} [FreeUl Uj]
    {J : Joint Uj W V}
    (δ : J.Const) [δ.toMap.Here] [δ.toMap.Linear SeedC03.KB]
    {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {L : Joint U V D} [Shifted L] (hl : L.Linear SeedC03.KB)
    (Rig₀ : Diag.Rig δ.toStrong L Φ)
    {a : ℕ} {β : Beta} (ha : 0 < a) (hb : β.val = (a : ℝ)⁻¹)
    {A : ℕ → StageA D.G} (hA : StageA.ValidSeq β atTop A)
    (hg : ∀ n, (worldGuard Rig₀ β).Holds (A n).raw) :
    ∃ (ι' : Type 1) (U' : Ultrafilter ι'), FreeUl U' ∧
    ∃ (D' : Coh) (_ : D'.Here) (_ : D'.Linear SeedC03.KB),
    ∃ (N : Joint U' V D'), Shifted N ∧ N.Linear SeedC03.KB ∧
    ∃ (R : Diag.Rig δ.toStrong N Φ) (c : C12.CalBase T D' a (Fin (4 * a)) (ZSeq G ι')),
      c.Valid R

end C11

end Conjectures.Bsd.PatchC09C13Faithful
