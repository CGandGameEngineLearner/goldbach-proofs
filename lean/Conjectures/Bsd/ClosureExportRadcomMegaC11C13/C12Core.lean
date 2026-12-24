import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.LimitDiag
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C08Ext
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.C12Diag

/-!
C12 core definitions: Rot, FrameSet, Setting, LineAction, Oven, SpectrumLaws,
CalBase, BasisStage, Calibration, ReadyOvens, BakeTheory, Pairing, Aligned,
Span, Launch, Ground, Synthesis.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C12/{FrameSet,Line/Action,Oven,Spectrum,Aligned,Axes,BasisStage,BasisWitness,Calibration}.lean,
C12/Calibration/{Base,Witness}.lean, C12/Diag/BakeTheory.lean.
-/

noncomputable section
universe u

namespace Conjectures.Bsd.RadcomMegaC11C13.C12

open Filter Set Topology
open scoped Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08 (Profile CoreAction PadSupply)
open Conjectures.Bsd.SeedC10C13
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC11C13 (onSet)
open Conjectures.Bsd.RadcomMegaC11C13
open Conjectures.Bsd.RadcomMegaC11C13.Diag

def zS {G : QGroup} (z : Z G) : ℍ := z.R • (z.g : ℍ)

/-! ## 1. Rot, FrameSet, Setting (`C12/FrameSet.lean`) -/

abbrev Rot (a : ℕ) := {U : QMat (Fin a) (Fin a) // U ∈ unitary (QMat (Fin a) (Fin a))}

structure FrameSet (a : ℕ) (I : Type) [Finite I] where
  carrier : Set (QMat (Fin a) I)
  compact : IsCompact ((fun (A : QMat (Fin a) I) (p : Fin a × I) => A p.1 p.2) '' carrier)
  nonempty : carrier.Nonempty

abbrev FrameSet.Val {a : ℕ} {I : Type} [Finite I] (S : FrameSet a I) := S.carrier
abbrev FrameSet.PairVal {a : ℕ} {I : Type} [Finite I] (S : FrameSet a I) :=
  (S.Val × S.Val) × Rot a

inductive Setting (Z : Type*) where
  | hor (q : ℍˣ)
  | vert (q : ℍˣ) (t : Z)

def Setting.val {Z : Type*} (s : Z → ℍ) : Setting Z → ℍ
  | .hor q => q.val
  | .vert q t => q.val * s t

/-! ## 2. Oven (`C12/Oven.lean`) -/

structure Oven (T : Tower) (D : Coh) (Z : Type 1) where
  Kept : (Z → Pen T D.C) → Prop

namespace Oven

variable {T : Tower} {D : Coh} {Z : Type 1} (O : Oven T D Z)

class Laws [D.C.Linear KB] [One Z] : Prop where
  supp {F} : O.Kept F → ∀ z, (F z).supp = (F 1).supp
  dom {F} : O.Kept F → ∀ z, (F z).dom = (F 1).dom
  iso {F G} : O.Kept F → (∀ z, (G z).supp = (F z).supp) →
    (∀ z, (G z).dom = (F z).dom) →
    (∀ z, ∃ f, (F z).Iso (G z) f) → O.Kept G
  pull {F s P b} : O.Kept F → P.Allowed →
    O.Kept (fun z => PenX.pull (F z) s P b)
  ren {F s f} : O.Kept F → (∀ i ∈ s, color (f i) = color i) →
    O.Kept (fun z => PenX.ren (F z) s f)
  slice {F s b} : O.Kept F → O.Kept (fun z => PenX.slice (F z) s b)
  prod {F G} : O.Kept F → O.Kept G →
    (∀ z, PenX.Sound (F z) D.Bundle) → (∀ z, PenX.Sound (G z) D.Bundle) →
    Disjoint (F 1).supp (G 1).supp →
    O.Kept (fun z => PenX.prod (F z) (G z))
  coker {F G d s} : O.Kept F →
    (∀ z, PenX.Sound (F z) D.Bundle) → (∀ z, PenX.Family (G z)) →
    (∀ z, PenX.CokerOf (G z) (F z) d s) → O.Kept G

structure Heat (Y : CohTests T D.C) : Prop where
  kept {s : Finset ℕ} : (∀ i ∈ s, color i = .E) → O.Kept (fun _ => Y.fam s)

structure Stable [One Z] (s : Z → ℍ) : Prop where
  deg {F z u} : O.Kept F → ‖s z‖ = 1 → u ∈ (F 1).dom →
    D.d ((F z).obj u) = D.d ((F 1).obj u)

end Oven

/-! ## 3. Spectrum Laws & Calibrated (`C12/Spectrum.lean`) -/

class SpectrumLaws {a : ℕ} {T : Tower} {D : Coh} [D.C.Linear KB]
    (S : Spectrum T D a) : Prop where
  family {F v} : S.Shows F v → PenX.Family F
  axis {F v} : S.Shows F v → ∀ i ∈ F.supp, color i = .E
  rank {F v} : S.Shows F v → ∀ {u}, u ∈ F.dom → D.r (F.obj u) = 1
  neutral {F v} : S.Shows F v → D.Neutral (F.obj 0)
  semi {F v} : S.Shows F v → ∀ {u}, u ∈ F.dom →
    D.Semi (F.obj u) (hmatInner u (Spectrum.matrix F.supp v).cov)
  congr {F v w} : S.Shows F v → (∀ i ∈ F.supp, v i = w i) → S.Shows F w
  iso {F G v f} : S.Shows F v → F.Iso G f → PenX.Family G → G.supp = F.supp → S.Shows G v
  prod {F G v} : S.Shows F v → S.Shows G v → Disjoint F.supp G.supp →
    S.Shows (PenX.prod F G) v
  joint {F G H v} : S.Shows F v → S.Shows G v → PenX.Joint H F G → PenX.Family H →
    S.Shows H v
  slice {F v s} : S.Shows F v → s ⊆ F.supp → S.Shows (PenX.slice F s 0) v
  ren {F v s f} : S.Shows F v → (∀ i ∈ s, color i = .E) →
    (∀ i ∈ s, f i ∈ F.supp) → S.Shows (PenX.ren F s f) (v ∘ f)
  of_one {F v} : PenX.IsOne F → S.Shows F v
  exists_shows {s} : (∀ i ∈ s, color i = .E) → ∀ v, ∃ F, S.Shows F v ∧ F.supp = s

def penGram {T : Tower} {C : Sheet} [C.Tensor]
    (F : Pen T C) (_Y : CohTests T C) (_nu : C.Ob → ℝ) (W : HMat ℕ) : HMat ℕ :=
  onSet (F.supp : Set ℕ) W

structure SpectrumCalibrated {a : ℕ} {T : Tower} {D : Coh}
    (S : Spectrum T D a) (Y : CohTests T D.C) : Prop where
  gram {F v} : S.Shows F v → penGram F Y D.d 0 = (Spectrum.matrix F.supp v).cov

/-! ## 4. CalBase & BasisStage (`C12/Calibration/*`, `C12/BasisStage.lean`) -/

structure CalBase (T : Tower) (D : Coh) (a : ℕ) (I : Type) (Z : Type*) where
  v : I → SeedC03.QCol (Fin a)
  F : I → Setting Z → Pen T D.C
  N : D.G.Ob

namespace CalBase

variable {T : Tower} {ι : Type u} {U : Ultrafilter ι} {W V D : Coh}
variable [W.Here] [V.Core] [D.Core] {G : QGroup} {Φ : CoreAction W G}
variable {f : W.Strong V} {L : Joint U V D} {a : ℕ} {I : Type} [Fintype I]

def Good (c : CalBase T D a I (ZSeq G ι)) (_s : ZSeq G ι → ℍ) : Prop :=
  Function.Bijective (fun x : I → ℝ => ∑ i, x i • c.v i) ∧
  ∀ i (r : Setting (ZSeq G ι)), (c.F i r).supp = {1} ∧
    ∃ u ∈ (c.F i r).dom, D.r ((c.F i r).obj u) = 1

structure Packs (c : CalBase T D a I (ZSeq G ι)) (f : W.Strong V) (L : Joint U V D) where
  P : Pack f L
  H : ℍˣ → HMat ℕ → Pack f L
  shift : ℍˣ → ι → ℝ

structure Packs.Valid {c : CalBase T D a I (ZSeq G ι)} (p : c.Packs f L) (M : Rig f L Φ) : Prop where
  nl : p.P.NL
  tgt : p.P.base = c.N
  tgt_hor (i : I) (q) (l) : (p.H q l).base = D.η.ob ((c.F i (.hor q)).obj l)
  ready (i : I) (q) (l) : M.Ready (p.shift q) p.P fun z => (c.F i (.vert q z)).obj l

structure Valid [D.C.Linear KB] (c : CalBase T D a I (ZSeq G ι)) (M : Rig f L Φ) : Prop where
  good : c.Good (fun z => zS (z.lim U))
  nonempty_I : Nonempty I
  witnesses : ∃ P : Pack f L, P.NL ∧ P.base = c.N ∧
    ∀ i q, ∃ sh : ι → ℝ, M.Ready sh P fun z => (c.F i (.vert q z)).obj (.diagId {1})

end CalBase

structure BasisStage (T : Tower) (D : Coh) (a : ℕ) (I : Type) (Z : Type*) where
  v : I → SeedC03.QCol (Fin a)
  F : I → Setting Z → Pen T D.C

namespace BasisStage

variable {T : Tower} {D : Coh} {a : ℕ} {I : Type} {Z : Type*} (c : BasisStage T D a I Z)

def read (s : Z → ℍ) (i : I) (r : Setting Z) : SeedC03.QCol (Fin a) :=
  c.v i * (QMat.of (fun (_ _ : Unit) => r.val s)
    ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩ : QMat Unit Unit)

def pair (i j : I) (r t : Setting Z) : Pen T D.C :=
  PenX.prod (c.F i r) (PenX.ren (c.F j t) {3} (Equiv.swap 1 3))

structure Good [D.C.Linear KB] [Fintype I] (s : Z → ℍ) : Prop where
  basis : Function.Bijective (fun x : I → ℝ => ∑ i, x i • c.v i)
  family (i r) : PenX.Family (c.F i r)
  supp (i r) : (c.F i r).supp = {1}
  neutral (i r) : D.Neutral ((c.F i r).obj 0)
  rk (i r) : ∃ u ∈ (c.F i r).dom, D.r ((c.F i r).obj u) = 1

structure Valid {ι : Type u} {U : Ultrafilter ι} {W V : Coh}
    [W.Here] [V.Core] [D.Core] [D.C.Linear KB] [Fintype I]
    {G : QGroup} {Φ : CoreAction W G} {F : W.Strong V} {L : Joint U V D}
    (c : BasisStage T D a I (ZSeq G ι)) (M : Rig F L Φ) : Prop where
  good : c.Good (fun z => zS (z.lim U))
  bake_hor (i : I) (q : ℍˣ) : BakeH F L (c.F i (.hor q))
  bake_vert (i : I) (q : ℍˣ) : BakeV M (fun z => c.F i (.vert q z))

end BasisStage

/-! ## 5. Calibration, BakeTheory, Pairing, Aligned, Synthesis -/

class Calibration : Prop where
  run [UPTheory] (T : Tower) [T.Laws] [TowerLevels T] [TowerBridge T]
    {ι κ : Type 1} {U : Ultrafilter ι} {H : Ultrafilter κ} [FreeUl U] [FreeUl H]
    {W V D0 D : Coh} [W.Here] [V.Here] [D0.Here] [D.Here] [W.Scaled]
    {upW : UPBundle U (fun _ => W.G)} [RepSplitting upW.D]
    [W.Linear KB] [V.Linear KB] [D0.Linear KB] [D.Linear KB]
    {F : W.Strong V} [F.toMap.Here] [F.toMap.Linear KB]
    {G : QGroup} {Φ : CoreAction W G} [CoreActionOptimal Φ]
    {L : Joint U V D0} [Shifted L] [Joint.Linear L KB]
    {M : Joint H D0 D} [Shifted M] [Joint.Linear M KB]
    {N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D} [Shifted N] [Joint.Linear N KB]
    {a : ℕ} {I : Type} [Fintype I]
    {c : CalBase T D0 a I (ZSeq G ι)} {R0 : Rig F L Φ} :
    Flatten Prod.mk (fun _ => V) (fun _ => L.lim) M.lim N.lim → c.Valid R0 →
    ∃ (R : Rig F N Φ) (b : BasisStage T D a I (ZSeq G (κ × ι))), b.Valid R

def horizOven {ι : Type 1} {U : Ultrafilter ι} {W D : Coh}
    [W.Here] [D.Core] (T : Tower) (F : W.Strong W) (L : Joint U W D) : Oven T D PUnit.{2} :=
  ⟨fun G => BakeH F L (G PUnit.unit)⟩

def vertOven {ι : Type 1} {U : Ultrafilter ι} {W D : Coh}
    [W.Here] [D.Core] {G : QGroup} {Φ : CoreAction W G} {F : W.Strong W}
    (T : Tower) {L : Joint U W D} (M : Rig F L Φ) : Oven T D (ZSeq G ι) :=
  ⟨fun H => BakeV M H⟩

structure ReadyOvens {ι : Type 1} {U : Ultrafilter ι} {W D : Coh}
    [W.Here] [D.Here] [D.Linear KB] {G : QGroup} {F : W.Strong W}
    (T : Tower) {L : Joint U W D} (i : Const L) {Φ : CoreAction W G}
    (M : Rig F L Φ) : Prop where
  hor : Oven.Laws (horizOven T F L)
  vert : Oven.Laws (vertOven T M)
  heat_h (Y : CohTests T W.C) : (horizOven T F L).Heat (Y.push i.c)
  heat_v (Y : CohTests T W.C) : (vertOven T M).Heat (Y.push i.c)
  stable : (vertOven T M).Stable (fun z => zS (z.lim U))

class BakeTheory : Prop where
  ready [UPTheory] {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [D.Linear KB] {G : QGroup} {F : W.Strong W}
    (T : Tower) [T.Laws]
    {L : Joint U W D} [Shifted L] (i : Const L)
    {Φ : CoreAction W G} [CoreActionOptimal Φ]
    (M : Rig F L Φ) :
    ReadyOvens T i M

structure Pairing {a : ℕ} {T : Tower} {V D : Coh} [V.Here] [D.Here] [D.C.Linear KB]
    {P : GoodSet} {G : QGroup} (S : Spectrum T D a) (i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop) (j : Fin a) (x : ℕ)
    (o : Renew.Output V D P G T) : Prop where
  valid : o.Valid i old new x
  mixes {H v y} (k : Fin 4) :
    S.Shows H v → H.supp = {y} → v y = Pi.single j (qb k) → x ≠ y →
      o.Mixes old x y H (fun z => ‖zS z + qb k‖ ^ 2)

structure Aligned {a : ℕ} {T : Tower} {V D : Coh} [V.Here] [D.Here] [D.C.Linear KB]
    {P : GoodSet} {G : QGroup} (S : Spectrum T D a) (i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop) : Prop where
  axis (j : Fin a) {x} : color x = .E → ∃ o, Pairing S i old new j x o

structure Span {Z : Type 1} [One Z] (s : Z → ℍ) : Prop where
  one : s 1 = 1
  sum (q : ℍ) : ∃ n, ∃ z : Fin n → Z, (∀ i, ‖s (z i)‖ = 1) ∧ ∑ i, s (z i) = q

structure Launch {T : Tower} {D : Coh} [D.C.Linear KB] {a : ℕ} {Z : Type 1} [One Z]
    (H : Oven T D PUnit.{2}) (V : Oven T D Z) (s : Z → ℍ)
    {I : Type} [Fintype I] (c : BasisStage T D a I Z) : Prop where
  good : c.Good s
  hor (i q) : H.Kept (fun _ => c.F i (.hor q))
  vert (i q) : V.Kept (fun z => c.F i (.vert q z))

structure Ground {T : Tower} {D : Coh} [D.C.Linear KB] {a : ℕ} {Z : Type 1} [One Z]
    (S : Spectrum T D a) (H : Oven T D PUnit.{2}) (V : Oven T D Z) (s : Z → ℍ) : Prop where
  hor {F v} : S.Shows F v → H.Kept (fun _ => F)
  vert (j : Fin a) {x : ℕ} : color x = .E → ∃ K : Z → Pen T D.C,
    V.Kept K ∧ (∀ z, PenX.Family (K z)) ∧ (∀ z, (K z).supp = {x}) ∧
    (∃ u ∈ (K 1).dom, D.r ((K 1).obj u) = 1) ∧
    (∀ {F v y q}, S.Shows F v → F.supp = {y} → x ≠ y → v y = Pi.single j q →
      ∀ z, D.d ((PenX.prod (K z) F).obj (QMat.unitRow x + QMat.unitRow y).sq) = ‖s z + q‖ ^ 2)

class Synthesis : Prop where
  build
    {T : Tower} [T.Laws] {D : Coh} [D.Strict] [D.Metric] [D.TensorCompat] [D.Linear KB]
    {a : ℕ} (ha : 0 < a)
    {Z : Type 1} [One Z] {s : Z → ℍ} (hs : Span s)
    {Y : CohTests T D.C} (hY : Y.Good)
    {H : Oven T D PUnit.{2}} [Oven.Laws H] {V : Oven T D Z} [Oven.Laws V]
    (hH : H.Heat Y) (hV : V.Heat Y)
    (st : V.Stable s)
    {I : Type} [Fintype I] {c : BasisStage T D a I Z} (hc : Launch H V s c) :
    ∃ S : Spectrum T D a, SpectrumLaws S ∧ SpectrumCalibrated S Y ∧ Ground S H V s

end Conjectures.Bsd.RadcomMegaC11C13.C12

namespace Conjectures.Bsd.RadcomMegaC11C13.Renew

open Filter Set Topology MeasureTheory
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08 (Profile CoreAction PadSupply)
open Conjectures.Bsd.SeedC10C13
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13
open Conjectures.Bsd.RadcomMegaC11C13.Diag
open Conjectures.Bsd.RadcomMegaC11C13.C12

structure VerticalInput {ι : Type u} {U : Ultrafilter ι}
    {W D : Coh} [W.Here] [D.Here] [D.C.Linear KB]
    (L : Joint U W D) {G : QGroup} (Ψ : CoreAction W G)
    (x : ℕ) {T : Tower} (K : ZSeq G ι → Pen T D.C) : Prop where
  family (z) : PenX.Family (K z)
  supp (z) : (K z).supp = {x}
  rank : ∃ u ∈ (K 1).dom, D.r ((K 1).obj u) = 1
  bake : ∃ (F' : W.Strong W) (M : Rig F' L Ψ), BakeV M K

structure PairInput {ι : Type u} {U : Ultrafilter ι}
    {W D : Coh} [W.Here] [D.Here] [D.C.Linear KB]
    (L : Joint U W D) {G : QGroup} (x : ℕ) {T : Tower} (K : ZSeq G ι → Pen T D.C)
    (y : ℕ) (H : Pen T D.C) (g : Z G → ℝ) : Prop where
  ne : x ≠ y
  color : color x = color y
  family : PenX.Family H
  supp : H.supp = {y}
  rank : ∃ u ∈ H.dom, D.r (H.obj u) = 1
  deg : D.d (H.obj 0) = 0
  cont : Continuous g
  mixed (z) :
    D.d ((PenX.prod (K z) H).obj (QMat.unitRow x + QMat.unitRow y).sq) = g (z.lim U)
  bake : ∃ F' : W.Strong W, BakeH F' L H

def Extension {ι : Type u} {U : Ultrafilter ι}
    {W D : Coh} [W.Here] [D.Here] [D.C.Linear KB] {P : GoodSet}
    (T : Tower) (L : Joint U W D) (i : W.Map D)
    {G : QGroup} (Ψ : CoreAction W G)
    (old : PhaseRF W P G → Prop) (new : PhaseRF D P G → Prop) : Prop :=
  ∀ {x : ℕ} {K : ZSeq G ι → Pen T D.C}, VerticalInput L Ψ x K →
    ∃ o : Output W D P G T, o.Valid i old new x ∧
      ∀ {y H g}, PairInput L x K y H g → o.Mixes old x y H g

class ExtensionTheory : Prop where
  extension [UPTheory] [EvalTheory] {ι : Type u} [Small.{1} ι]
    {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [W.Scaled] [D.Scaled] [W.TorComplete] [D.TorComplete]
    [D.Linear KB] (L : Joint U W D) [JointHere L] (i : Const L) [i.toMap.Here]
    {S : GoodSet} {G : QGroup} (R : Rotation (W.evalBase S) G)
    [CoreActionOptimal (mkRotor R).action] (pad : PadSupply (mkRotor R).action)
    (T : Tower) [T.Laws] :
    Extension (P := S) T L i.toMap (mkRotor R).action
      (fun F => F.Ready R) (fun F => F.Ready (R.push i.toStrong))

end Conjectures.Bsd.RadcomMegaC11C13.Renew
