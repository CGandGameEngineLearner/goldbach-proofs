import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt

/-!
Limit diagonal extensions, Joint / Shifted limits, Flatten / FlattenTheory,
and DiagTheory over RadcomC09C10.{FreeUl, UPBundle, UPLink, Ultra, Limit, LimitTheory}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C03/Limit/Diag.lean, C03/Limit/LinearDefs.lean, C03/Iteration/Flatten.lean.
-/

noncomputable section
universe u v w

namespace Conjectures.Bsd.RadcomMegaC11C13

open Filter Set Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.RadcomC09C10

/-! ## 1. Joint and Shifted limits -/

structure Joint {ι : Type u} (U : Ultrafilter ι) (W V : Coh) [W.Core] [V.Core] where
  up : UPBundle U (fun _ => W.G)
  lim : Limit U (fun _ => W) V up

namespace Joint

variable {ι : Type u} {U : Ultrafilter ι} {W V : Coh} [W.Core] [V.Core]

def ultra (L : Joint U W V) : Ultra U (fun _ => W) V L.up := L.lim.toUltra

def g (L : Joint U W V) : L.up.D.Map V.G := L.lim.g

class Linear (L : Joint U W V) (K : Type*) [Field K]
    [W.G.Linear K] [V.G.Linear K] : Prop where
  upLinear : ∃ _ : L.up.D.Linear K, L.lim.g.Linear K

end Joint

class Shifted {ι : Type u} {U : Ultrafilter ι} {W V : Coh}
    [W.Here] [V.Here] (L : Joint U W V) : Prop where
  lines : ∀ r : RP, L.lim.Lines (fun _ => W.place r) (V.place r)

class JointHere {ι : Type u} {U : Ultrafilter ι} {W V : Coh}
    [W.Here] [V.Here] (L : Joint U W V) : Prop where
  spec : ∀ r : RP, L.lim.Specializes (fun _ => W.place r) (V.place r)

/-! ## 2. Diagonal strong extensions (`C03/Limit/Diag.lean`) -/

section DiagSec

variable {ι : Type u} {U : Ultrafilter ι}
variable {W : ι → Coh} {V Z : Coh}
variable [Z.Strict] [∀ i, (W i).Core] [V.Core]
variable {up : UPBundle U (fun i => (W i).G)}
variable (L : Ultra U W V up) (F : ∀ i, Z.Strong (W i))

structure DiagLaw (g : Z.G.Map V.G) [g.PP] (l : Z.G.Ob → UPLink up L.g) : Prop where
  src (X) : (l X).src = fun i => (F i).g.ob X
  tgt (X) : (l X).tgt = g.ob X
  arr {X Y f} : Arr.On f X Y →
    (l X).Arr (l Y) (fun i => (F i).g.arr f) (g.arr f)
  cut {X A} : A ≤ X.full → (l X).Cut (fun i => (F i).g.cut A) (g.cut A)
  one : (l 1).IsOne
  mul (X Y) : (l X).IsMul (l Y) (l (X * Y))
  plus (X Y) : (l X).IsPlus (l Y) (l (HasPlus.plus X Y))

structure Diag extends Z.Strong V where
  l : Z.G.Ob → UPLink up L.g
  law : DiagLaw L F g l
  passes {A} : Z.Bundle A →
    L.Pass (fun i => (F i).c.ob A) (l (Z.η.ob A)) (c.ob A)

end DiagSec

structure ConstLaw {ι : Type u} {U : Ultrafilter ι} {Z V : Coh}
    [Z.Core] [V.Core] {up : UPBundle U (fun _ => Z.G)}
    (L : Ultra U (fun _ => Z) V up) (g : Z.G.Map V.G) [g.PP]
    (l : Z.G.Ob → UPLink up L.g) : Prop where
  src (X) : (l X).src = fun _ => X
  tgt (X) : (l X).tgt = g.ob X
  arr {X Y f} : Arr.On f X Y → (l X).Arr (l Y) (fun _ => f) (g.arr f)
  cut {X A} : A ≤ X.full → (l X).Cut (fun _ => A) (g.cut A)
  one : (l 1).IsOne
  mul (X Y) : (l X).IsMul (l Y) (l (X * Y))
  plus (X Y) : (l X).IsPlus (l Y) (l (HasPlus.plus X Y))

structure Const {ι : Type u} {U : Ultrafilter ι} {Z V : Coh}
    [Z.Core] [V.Core] (L : Joint U Z V) extends Z.Strong V where
  l : Z.G.Ob → UPLink L.up L.g
  law : ConstLaw L.ultra g l
  passes {A} : Z.Bundle A →
    L.ultra.Pass (fun _ => A) (l (Z.η.ob A)) (c.ob A)

def Const.strong {ι : Type u} {U : Ultrafilter ι} {Z V : Coh}
    [Z.Core] [V.Core] {L : Joint U Z V} (i : Const L) : Z.Strong V :=
  i.toStrong

def Const.blink {ι : Type u} {U : Ultrafilter ι} {Z V : Coh}
    [Z.Core] [V.Core] {L : Joint U Z V} (i : Const L) {A : Z.C.Ob} (h : Z.Bundle A) :
    L.ultra.BLink :=
  ⟨fun _ => A, i.c.ob A, i.l (Z.η.ob A), i.passes h⟩

/-! ## 3. Flattening (`C03/Iteration/Flatten.lean`) -/

structure Flatten
    {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)}
    (z : ∀ i, κ i → Ω)
    (W : Ω → Coh) [∀ ω, (W ω).Core]
    {X : ι → Coh} [∀ i, (X i).Core]
    {Y : Coh} [Y.Core]
    {upK : ∀ i, UPBundle (V i) (fun j => (W (z i j)).G)}
    {upL : UPBundle U (fun i => (X i).G)}
    {upM : UPBundle (fubiniOn U V z) (fun ω => (W ω).G)}
    (K : ∀ i, Limit (V i) (fun j => W (z i j)) (X i) (upK i))
    (L : Limit U X Y upL)
    (M : Limit (fubiniOn U V z) W Y upM) where
  inj : fubiniOnInj z
  Glue : (∀ i, UPLink (upK i) (K i).g) → UPLink upL L.g → UPLink upM M.g → Prop
  glue_mid {l m n} : Glue l m n → ∀ᶠ i in (U : Filter ι), (l i).tgt = m.src i
  glue_src {l m n} : Glue l m n →
    ∀ᶠ i in (U : Filter ι), ∀ᶠ j in (V i : Filter (κ i)), n.src (z i j) = (l i).src j
  glue_tgt {l m n} : Glue l m n → n.tgt = m.tgt
  glue_congr {l l' m n} : Glue l m n → (∀ᶠ i in (U : Filter ι), l i = l' i) → Glue l' m n
  glue_cut {l m n} : Glue l m n →
    ∀ {d : ∀ ω, (W ω).G.Cut} {e : ∀ i, (X i).G.Cut} {f},
      (∀ᶠ i in (U : Filter ι), (l i).Cut (fun j => d (z i j)) (e i)) →
      (n.Cut d f ↔ m.Cut e f)
  glue_arr {l m n l' m' n'} : Glue l m n → Glue l' m' n' →
    ∀ {d : ∀ ω, (W ω).G.Arr} {e : ∀ i, (X i).G.Arr} {f},
      (∀ᶠ i in (U : Filter ι), (l i).Arr (l' i) (fun j => d (z i j)) (e i)) →
      (n.Arr n' d f ↔ m.Arr m' e f)
  exists_flat_of (l : ∀ i, UPLink (upK i) (K i).g) (m : UPLink upL L.g) :
    (∀ᶠ i in (U : Filter ι), (l i).tgt = m.src i) →
    ∀ {A : ∀ ω, (W ω).G.Ob},
      (∀ᶠ i in (U : Filter ι), ∀ᶠ j in (V i : Filter (κ i)), A (z i j) = (l i).src j) →
      ∃ n, Glue l m n ∧ n.src = A
  exists_outer_of (l : ∀ i, UPLink (upK i) (K i).g) (n : UPLink upM M.g) :
    (∀ᶠ i in (U : Filter ι), ∀ᶠ j in (V i : Filter (κ i)), n.src (z i j) = (l i).src j) →
    ∀ {B : ∀ i, (X i).G.Ob},
      (∀ᶠ i in (U : Filter ι), (l i).tgt = B i) →
      ∃ m, Glue l m n ∧ m.src = B
  glue_pass {l m n} : Glue l m n →
    ∀ {A : ∀ ω, (W ω).C.Ob} {B : ∀ i, (X i).C.Ob} {C},
      (∀ᶠ i in (U : Filter ι), (K i).Pass (fun j => A (z i j)) (l i) (B i)) →
      (M.Pass A n C ↔ L.Pass B m C)
  BMGlue : (∀ i, UPLink (upK i) (K i).g) → L.BLink → M.BLink → Prop
  bm_glue {l b c} : BMGlue l b c → Glue l b.g c.g
  bm_tgt {l b c} : BMGlue l b c → c.tgt = b.tgt
  bm_of_ui {l} {b : L.BLink} {c : M.BLink} :
    Glue l b.g c.g →
    (∀ᶠ i in (U : Filter ι), (K i).Pass (fun j => c.src (z i j)) (l i) (b.src i)) →
    BMGlue l b c
  exists_bm_of {l m} (c : M.BLink) : Glue l m c.g →
    ∃ b, BMGlue l b c ∧ b.g = m

class FlattenTheory : Prop where
  exists_flatten
    {ι : Type u} {κ : ι → Type v} {Ω : Type w}
    [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω] [UPTheory]
    {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)} [FreeUl U] [∀ i, FreeUl (V i)]
    {z : ∀ i, κ i → Ω} (hz : fubiniOnInj z)
    (W : Ω → Coh) [∀ ω, (W ω).Core]
    {X : ι → Coh} [∀ i, (X i).Core]
    {Y : Coh} [Y.Core]
    {upK : ∀ i, UPBundle (V i) (fun j => (W (z i j)).G)}
    {upL : UPBundle U (fun i => (X i).G)}
    (K : ∀ i, Limit (V i) (fun j => W (z i j)) (X i) (upK i))
    (L : Limit U X Y upL) :
    ∃ upM : UPBundle (fubiniOn U V z) (fun ω => (W ω).G),
    ∃ M : Limit (fubiniOn U V z) W Y upM,
      Nonempty (Flatten z W K L M)

class DiagTheory : Prop where
  exists_const
    {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {Z V : Coh} [Z.Core] [V.Core] (L : Joint U Z V) :
    Nonempty (Const L)
  exists_diag
    {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} {V Z : Coh} [Z.Core] [∀ i, (W i).Core] [V.Core]
    {up : UPBundle U (fun i => (W i).G)}
    (L : Ultra U W V up) (F : ∀ i, Z.Strong (W i)) :
    Nonempty (Diag L F)

class UPBundleExists : Prop where
  exists_bundle {ι : Type u} [Small.{1} ι] [UPTheory]
    (U : Ultrafilter ι) (C : ι → Sheet)
    [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
    [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength] :
    Nonempty (UPBundle U C)

end Conjectures.Bsd.RadcomMegaC11C13
