import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.LimitDiag
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C08Ext
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C12Diag
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C12Core

/-!
C11 core definitions: LaneData, Raw, Guard, Realize, Vis, Sim, Sample, PiData,
Plane, Step, StageA, worldGuard, GVal, CoupledPlane, GradeStep, WordOps, Assign,
OpStep, StageE, PairBox, BoxLaws, Palette.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C05/FrameBridge/Lane.lean, C11/Match/StageA.lean, C11/World/*, C11/Couple/*,
C11/GVal/*, C11/StageE.lean, C11/Pad/Defs.lean, C11/Palette/*.
-/

noncomputable section
universe u

namespace Conjectures.Bsd.RadcomMegaC11C13.C11

open Filter Set Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08 (Profile CoreAction PadSupply)
open Conjectures.Bsd.SeedC10C13 Conjectures.Bsd.SeedC10C13b Conjectures.Bsd.SeedC10C13c
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13
open Conjectures.Bsd.RadcomMegaC11C13.Diag
open Conjectures.Bsd.RadcomMegaC11C13.C12

/-! ## 1. LaneData, Raw, Guard, StageA (`C05/FrameBridge/Lane.lean`, `C11/World/Raw.lean`, `C11/Match/StageA.lean`) -/

structure LaneData (Lam : Type*) (r : ℕ) where
  w : Lam → ℝ
  pi : Lam → Equiv.Perm (Fin r)
  centered : Bool

def LaneData.Valid {Lam : Type*} {r : ℕ} (L : LaneData Lam r) : Prop :=
  ∀ l : Lam, 0 ≤ L.w l

structure Raw {C : Sheet} [C.Tensor] (W : C.Ob) (sigma : Type) extends Quat W sigma where
  corr : SeedC03.QCol sigma → ℝ

structure Raw.Valid {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.Linear KB]
    {W : C.Ob} {sigma : Type} [Finite sigma] (w : Raw W sigma) (beta : Beta) : Prop where
  beta_pos : 0 < (beta : ℝ)
  nonneg : ∀ x, 0 ≤ w.corr x

structure Guard (C : Sheet) [C.Tensor] where
  Holds : {X : C.Ob} → {sigma : Type} → [Finite sigma] → [DecidableEq sigma] →
    Raw X sigma → Prop

structure Guard.Valid {C : Sheet} [C.Tensor] [C.Linear KB] (G : Guard C) (beta : Beta) : Prop where
  beta_pos : 0 < (beta : ℝ)

structure StageA (C : Sheet) [C.Length] [C.Complete] [C.Tensor] [C.Linear KB] where
  r : ℕ
  n : ℕ
  Lam : Type
  fintype : Fintype Lam
  decEq : DecidableEq Lam
  P : @PermObj C _ _ Lam (Fin r) (Fintype.finite fintype)
  raw : letI : Finite Lam := Fintype.finite fintype; Raw P.X.total (Fin r × Bool)
  T : Twin r →ₗ[ℝ] SeedC03.QCol (Fin r × Bool)
  grid : letI : Finite Lam := Fintype.finite fintype; WordGrid P.X.total ((Fin r × Bool) ⊕ Unit) Lam (Fin r → ℤ)

namespace StageA

variable {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Linear KB] (A : StageA C)

abbrev W : C.Ob :=
  letI : Finite A.Lam := Fintype.finite A.fintype
  A.P.X.total

def lane : LaneData A.Lam A.r where
  w l := letI : Finite A.Lam := Fintype.finite A.fintype; (A.P.X.part l).rk
  pi := letI : Finite A.Lam := Fintype.finite A.fintype; A.P.π
  centered := true

structure Valid [C.Rectangle] (beta : Beta) (K gamma eps : ℝ) : Prop where
  lane : A.lane.Valid
  n_pos : 0 < A.n
  raw : letI : Finite A.Lam := Fintype.finite A.fintype; A.raw.Valid beta
  width : letI : Finite A.Lam := Fintype.finite A.fintype; A.P.GoodWidth K gamma A.n
  eps_nonneg : 0 ≤ eps
  tr_bound : -eps * Real.sqrt A.n ≤ (traceTest A.T).mat.tr

structure ValidSeq [C.Rectangle] (beta : Beta) (l : Filter ℕ) (A : ℕ → StageA C) : Prop where
  large : Tendsto (fun i => (A i).n) l atTop
  valid : ∃ (K gamma : ℝ) (eps : ℕ → ℝ), 1 ≤ K ∧ 0 < gamma ∧
    Tendsto eps l (𝓝 0) ∧ ∀ i, 0 ≤ eps i ∧ (A i).Valid beta K gamma (eps i)

end StageA

/-! ## 2. Realize, Vis, Sim, worldGuard (`C11/World/{Realize,Sim,Ready,RigGuard}.lean`) -/

abbrev PProbe := ℍ × (Fin 2 → ℝ)

def PProbe.translate {G : QGroup} (p : PProbe) (z : Z G) : PProbe :=
  (p.1 * (z.g : ℍ), fun j => p.2 j * z.R)

def Quat.translate {G : QGroup} {sigma : Type} (x : SeedC03.QCol sigma) (z : Z G) :
    SeedC03.QCol sigma :=
  QMat.of (fun i j => x i j * (z.g : ℍ)) <| by
    obtain ⟨s, t, h⟩ := x.isFinite
    exact ⟨s, t, fun i j nz => h (fun h0 => nz (by simp [h0]))⟩

structure Realize (G : QGroup) {ι : Type u} {U : Ultrafilter ι} {W T D : Coh}
    [W.Here] [T.Core] [D.Core] (F : W.Strong T) (L : Joint U T D) (P : Type) where
  base : Pack F L
  probe : P → D.G.Cut

structure Vis {C : Sheet} (X : C.Ob) where
  cut : C.Cut
  le : cut ≤ X.full

def Sim {G : QGroup} {ι : Type u} {U : Ultrafilter ι} {W T D : Coh}
    [W.Here] [T.Core] [D.Core] {F : W.Strong T} {L : Joint U T D} {P : Type}
    (r : Realize G F L P) (X : D.G.Ob) (_w : Words X P) (tr : P → Z G → P)
    (beta : Beta) (_v : Vis X) : Prop :=
  0 < (beta : ℝ) ∧ ∀ p : P, ∀ z : Z G, r.probe (tr p z) ≤ X.full ∧ r.base.base = X

def Realize.Ready {G : QGroup} {ι : Type u} {U : Ultrafilter ι} {W T D : Coh}
    [W.Here] [T.Core] [D.Core] {F : W.Strong T} {L : Joint U T D} {P : Type}
    {Φ : CoreAction W G} (r : Realize G F L P) (M : Rig F L Φ) : Prop :=
  r.base.NL ∧ ∀ p : P, r.base.Wit (r.probe p) ∧ ∃ A X, M.code A X

def Realize.Final {G : QGroup} {ι : Type u} {U : Ultrafilter ι} {W T D : Coh}
    [W.Here] [T.Core] [D.Core] {F : W.Strong T} {L : Joint U T D} {P : Type}
    (r : Realize G F L P) (X : D.G.Ob) (w : Words X P) (tr : P → Z G → P) : Prop :=
  ∃ v : Vis X, Sim r X w tr ⟨1, one_pos, le_rfl⟩ v

def Realize.Padded {G : QGroup} {ι : Type u} {U : Ultrafilter ι} {W T D : Coh}
    [W.Here] [T.Core] [D.Core] {F : W.Strong T} {L : Joint U T D} {P : Type}
    {Φ : CoreAction W G} (r : Realize G F L P) (M : Rig F L Φ) (X : D.G.Ob)
    (reg : ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], Prop) : Prop :=
  r.Ready M ∧ ∃ Q : Pack F L, Q.base = X ∧ Q.NL ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], reg I → ∀ p : P, Q.Wit (r.probe p))

def worldGuard {ι : Type u} {U : Ultrafilter ι} {W T D : Coh}
    [W.Here] [T.Core] [D.Core] {G : QGroup} {Φ : CoreAction W G}
    {F : W.Strong T} {L : Joint U T D} (M : Rig F L Φ) (beta : Beta) : Guard D.G where
  Holds {X sigma} _ _ _w :=
    ∃ (r : Realize G F L (SeedC03.QCol sigma)) (v : Vis X),
      r.base.base = X ∧ v.cut ≤ X.full ∧ 0 < (beta : ℝ) ∧ r.Ready M

/-! ## 3. Sample, PiData, Plane, Step (`C11/World/{Sample,Plane,Step}.lean`, `C11/Couple/Pi.lean`) -/

abbrev GBin := Matrix (Fin 2) (Fin 2) ℝ
abbrev TBin := Matrix (Fin 2) (Fin 2) ℤ
abbrev GVal := GBin × TBin

structure Sample (C : Sheet) [C.Tensor] (beta : Beta) where
  W : C.Ob
  sigma : Type
  fintype : Fintype sigma
  decEq : DecidableEq sigma
  raw : Raw W sigma
  chainStrict : Prop

namespace Sample

structure Valid {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.Linear KB]
    {beta : Beta} (s : Sample C beta) : Prop where
  raw : letI : Finite s.sigma := Fintype.finite s.fintype; s.raw.Valid beta

structure ValidSeq {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.Linear KB]
    {beta : Beta} (u : Ultrafilter ℕ) (S : Finset TBin) (s : ℕ → Sample C beta) : Prop where
  nonempty : S.Nonempty
  valid : ∀ᶠ i in (u : Filter ℕ), (s i).Valid

end Sample

structure PiData {C : Sheet} (W : C.Ob) where
  cut : C.Cut
  le : cut ≤ W.full

structure PiData.ValidSeq {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.Linear KB]
    {beta : Beta} (u : Ultrafilter ℕ) (S : Finset TBin) (s : ℕ → Sample C beta)
    (P : (i : ℕ) → PiData (s i).W) : Prop where
  valid : ∀ᶠ i in (u : Filter ℕ), (P i).cut ≤ (s i).W.full

structure Plane {C : Sheet} [C.Tensor] (beta : Beta) (X : C.Ob) where
  words : Words X PProbe
  chart : ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], Chart (X.columnShell) ℝ

def Plane.Valid {C : Sheet} [C.Tensor] {beta : Beta} {X : C.Ob} (_w : Plane beta X) : Prop :=
  0 < (beta : ℝ) ∧ Nonempty (Chart (X.word Unit).columnShell ℝ)

structure Step {u : Ultrafilter ℕ} {C D : Sheet}
    [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked] [C.ProductLength]
    [D.Ab] [D.Tensor] [D.Length] [D.Ranked]
    {up : UPBundle u (fun _ => C)} (f : up.D.Map D) (beta : Beta) where
  l : UPLink up f
  cen : Plane beta l.tgt
  unc : Plane beta l.tgt

def Step.Valid {u : Ultrafilter ℕ} {C D : Sheet}
    [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked] [C.ProductLength]
    [D.Ab] [D.Tensor] [D.Length] [D.Ranked]
    {up : UPBundle u (fun _ => C)} {f : up.D.Map D} {beta : Beta}
    (w : Step f beta) (s : ℕ → Sample C beta) : Prop :=
  w.cen.Valid ∧ w.unc.Valid ∧ ∀ᶠ i in (u : Filter ℕ), w.l.src i = (s i).W

/-! ## 4. GradeStep, WordOps, Assign, OpStep, StageE, Palette -/

structure CoupledPlane {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] {beta : Beta}
    (S : Finset TBin) {X : C.Ob} (cen unc : Plane beta X)
    (L : SheetLabel X (Multiplicative TBin)) : Prop where
  cen_valid : cen.Valid
  unc_valid : unc.Valid
  nonempty : S.Nonempty

structure GradeStep {u : Ultrafilter ℕ} {C D : Sheet}
    [C.Ab] [C.Length] [C.Ranked] [C.Tensor] [C.Rectangle] [C.ProductLength]
    [D.Ab] [D.Length] [D.Ranked] [D.Complete] [D.Tensor]
    {up : UPBundle u (fun _ => C)} {f : up.D.Map D} [f.Sym] {beta : Beta}
    (S : Finset TBin) [Nonempty S] (s : ℕ → Sample C beta)
    (w : Step f beta) (L : SheetLabel w.l.tgt (Multiplicative TBin)) : Prop where
  coupled : CoupledPlane S w.cen w.unc L

structure WordOps {C : Sheet} [C.Tensor] (X : C.Ob) where
  point : ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], C.Cut

def WordOps.Rich {C : Sheet} [C.Tensor] {X : C.Ob} (Q : WordOps X) (_w : Words X PProbe) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
    Q.point I ≤ X.full ∧ Nonempty (Chart (X.word I).columnShell ℝ)

structure Assign {u : Ultrafilter ℕ} {C D : Sheet}
    [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked] [C.ProductLength]
    [D.Ab] [D.Tensor] [D.Length] [D.Ranked]
    {up : UPBundle u (fun _ => C)} {f : up.D.Map D} {beta : Beta}
    (s : ℕ → Sample C beta) (w : Step f beta) where
  letter : D.Cut
  word : ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], D.Cut

structure OpStep {u : Ultrafilter ℕ} {C D : Sheet}
    [C.Ab] [C.Length] [C.Ranked] [C.Tensor] [C.Rectangle] [C.ProductLength]
    [D.Ab] [D.Length] [D.Ranked] [D.Complete] [D.Tensor]
    {up : UPBundle u (fun _ => C)} {f : up.D.Map D} [f.Sym] {beta : Beta}
    (S : Finset TBin) [Nonempty S] (s : ℕ → Sample C beta)
    (w : Step f beta) (L : SheetLabel w.l.tgt (Multiplicative TBin))
    (A : Assign s w) (P : ∀ n, WordOps (s n).W) (Q : WordOps w.l.tgt) : Prop where
  rich : Q.Rich w.cen.words
  letter_le : A.letter ≤ w.l.tgt.full
  consistent : ∀ n, (P n).point Unit ≤ (s n).W.full

structure StageE {C : Sheet} [C.Tensor] (X : C.Ob) (a : ℕ)
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] where
  S : FrameSet a I
  base : C.Cut

def StageE.Valid {C : Sheet} [C.Tensor] {X : C.Ob} {a : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (e : StageE X a I) (w : Words X PProbe) (P : WordOps X) : Prop :=
  e.S.carrier.Nonempty ∧ P.Rich w

structure PairBox {C : Sheet} [C.Tensor] {beta : Beta} {X : C.Ob}
    (w : Plane beta X) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] where
  carrier : C.Cut
  le : carrier ≤ X.full

def Plane.BoxLaws {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] {beta : Beta} {X : C.Ob}
    (w : Plane beta X) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (b : PairBox w I) : Prop :=
  w.Valid ∧ b.carrier ≤ X.full ∧ 0 < len b.carrier

structure Palette (G : QGroup) {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Core] [D.Core] (F : W.Strong V) (L : Joint U V D)
    {beta : Beta} {X : D.G.Ob} (w : Plane beta X)
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] where
  unary : ℍ → D.C.Ob
  pair : ℍ → ℍ → D.C.Ob

def Palette.Valid {G : QGroup} {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Core] [D.Core] {F : W.Strong V} {L : Joint U V D}
    {Φ : CoreAction W G} {beta : Beta} {X : D.G.Ob} {w : Plane beta X}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Palette G F L w I) (_M : Rig F L Φ) (b : PairBox w I) : Prop :=
  w.BoxLaws b ∧ ∀ q : ℍ, D.Bundle (p.unary q) ∧ ∃ P : Pack F L, P.base = X

def Palette.Neutral {G : QGroup} {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
    [W.Here] [V.Core] [D.Core] {F : W.Strong V} {L : Joint U V D}
    {beta : Beta} {X : D.G.Ob} {w : Plane beta X}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : Palette G F L w I) : Prop :=
  ∀ q : ℍ, D.Neutral (p.unary q)

end Conjectures.Bsd.RadcomMegaC11C13.C11
