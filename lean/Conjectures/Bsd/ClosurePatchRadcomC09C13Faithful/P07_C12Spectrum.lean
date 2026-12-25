import Mathlib
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful.P06_C11Stage

/-!
Faithful `C12` Oven, Spectrum (using REAL `penGram` with Euler polynomial interpolation!),
BasisStage, Calibration, Synthesis, Renew, `C12.Installer` (outputting real `MegaC14C15.Coh.Coords`),
and `C12.Stage` (over real `SeedEcTower.Tower`, `RadcomMegaC07C08.{cohN, strongN, UPP}`,
`RadcomC08Spine.PreserveCore`, and `TowerUnified.Tests`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
`C12/{Oven,Spectrum,BasisStage,Axes,Calibration,Aligned,Stage,Install,StageProof}.lean`,
`C12/Diag/BakeTheory.lean`, `C08/Extension/{Output,Input,Task}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.PatchC09C13Faithful

open Filter Set Topology
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC07 (QGroup Z Rotation PhaseRF)
open Conjectures.Bsd.SeedC08 (CoreAction Profile PadSupply)
open Conjectures.Bsd.SeedEcTower (Tower)
open Conjectures.Bsd.TowerUnified (Pen Tests)
open Conjectures.Bsd.RadcomC08Spine (PreserveCore)
open Conjectures.Bsd.RadcomMegaC07C08 (FreeUl cohN cohNIncl strongN)

universe u

namespace C12

/-! ## 1. Pencil helpers & `Oven` (`C12/Oven.lean`) -/

def penSlice {T : Tower} {C : Sheet} (F : Pen T C) (s : Finset ℕ) (b : SeedEcTower.HMat ℕ) : Pen T C where
  supp := s
  dom := {u | u.Width s ∧ u + b ∈ F.dom}
  obj u := F.obj (u + b)
  map u v t := F.map (u + b) (v + b) t
  map_on u v t := F.map_on (u + b) (v + b) t

def penPull {T : Tower} {C : Sheet} (F : Pen T C) (s : Finset ℕ) (P : SeedEcTower.QMat ℕ ℕ) (b : SeedEcTower.HMat ℕ) :
    Pen T C where
  supp := s
  dom := {u | u.Width s ∧ u.pull P + b ∈ F.dom}
  obj u := F.obj (u.pull P + b)
  map u v t := F.map (u.pull P + b) (v.pull P + b) (T.pull P t)
  map_on u v t := F.map_on (u.pull P + b) (v.pull P + b) (T.pull P t)

open Classical in
def hmatRenNat (A : SeedEcTower.HMat ℕ) (s : Finset ℕ) (f : ℕ → ℕ) : SeedEcTower.HMat ℕ :=
  ⟨SeedEcTower.QMat.of (fun i j => if i ∈ s ∧ j ∈ s then A (f i) (f j) else 0) ⟨s, s, by
    intro i j h
    by_cases hc : i ∈ s ∧ j ∈ s
    · exact hc
    · exact (h (ite_eq_right hc)).elim⟩,
   SeedEcTower.QMat.ext fun i j => by
     by_cases hc : j ∈ s ∧ i ∈ s
     · simp [SeedEcTower.QMat.adj, hc, A.star_apply]
     · have hc' : ¬ (i ∈ s ∧ j ∈ s) := fun h => hc h.symm
       simp [SeedEcTower.QMat.adj, hc, hc']⟩

def penRen {T : Tower} {C : Sheet} (F : Pen T C) (s : Finset ℕ) (f : ℕ → ℕ) : Pen T C where
  supp := s
  dom := {u | u.Width s ∧ hmatRenNat u s f ∈ F.dom}
  obj u := F.obj (hmatRenNat u s f)
  map u v t := F.map (hmatRenNat u s f) (hmatRenNat v s f) t
  map_on u v t := F.map_on (hmatRenNat u s f) (hmatRenNat v s f) t

def penIsOne {T : Tower} {C : Sheet} [C.Tensor] (F : Pen T C) : Prop :=
  F.supp = ∅ ∧ F.dom = {0} ∧ F.obj 0 = 1

def penJoint {T : Tower} {C : Sheet} [C.Tensor] (H F G : Pen T C) : Prop :=
  H.supp = F.supp ∪ G.supp ∧ ∀ u ∈ H.dom,
    H.obj u = F.obj (hmatOnSet (F.supp : Set ℕ) u) * G.obj (hmatOnSet (G.supp : Set ℕ) u)

def penSound {T : Tower} {C : Sheet} (F : Pen T C) (P : C.Ob → Prop) : Prop :=
  ∀ {u}, u ∈ F.dom → P (F.obj u)

structure PenFamily {T : Tower} {W : Coh} (F : Pen T W.C) : Prop extends MegaC14C15.PenExt.Ex F where
  bun : ∀ {u}, u ∈ F.dom → W.Bundle (F.obj u)
  rk_const : ∃ c : ℝ, ∀ {u}, u ∈ F.dom → W.r (F.obj u) = c

def penRk {T : Tower} {C : Sheet} [C.Length] (F : Pen T C) : ℝ :=
  letI := Classical.propDecidable
  if (0 : SeedEcTower.HMat ℕ) ∈ F.dom then (F.obj 0).rk else 0

structure PenCokerOf {T : Tower} {C : Sheet} (X Y : Pen T C) (d : SeedEcTower.HMat ℕ) (s : T.A) : Prop where
  supp : X.supp = Y.supp
  mem : s ∈ T.H d
  dom : Y.dom ⊆ X.dom
  shift {u} : u ∈ Y.dom → u + d ∈ Y.dom
  sequence : ∃ p : SeedEcTower.HMat ℕ → C.Arr,
    ∀ u ∈ Y.dom, ShortExact (Y.map u (u + d) s) (p u)

structure Oven (T : Tower) (D : Coh) (Z' : Type 1) where
  Kept : (Z' → Pen T D.C) → Prop

namespace Oven

variable {T : Tower} {D : Coh} {Z' : Type 1} (O : Oven T D Z')

structure Laws [D.C.Linear SeedC03.KB] [One Z'] : Prop where
  supp {F} : O.Kept F → ∀ z, (F z).supp = (F 1).supp
  dom {F} : O.Kept F → ∀ z, (F z).dom = (F 1).dom
  iso {F G} : O.Kept F → (∀ z, (G z).supp = (F z).supp) →
    (∀ z, (G z).dom = (F z).dom) → (∀ z, ∃ f, (F z).Iso (G z) f) → O.Kept G
  pull {F s P b} : O.Kept F → P.Allowed → O.Kept (fun z => penPull (F z) s P b)
  ren {F s f} : O.Kept F → (∀ i ∈ s, SeedEcTower.color (f i) = SeedEcTower.color i) →
    O.Kept (fun z => penRen (F z) s f)
  slice {F s b} : O.Kept F → O.Kept (fun z => penSlice (F z) s b)
  prod {F G} : O.Kept F → O.Kept G →
    (∀ z, penSound (F z) D.Bundle) → (∀ z, penSound (G z) D.Bundle) →
    Disjoint (F 1).supp (G 1).supp →
    O.Kept (fun z => penProd (F z) (G z))
  coker {F G d s} : O.Kept F →
    (∀ z, penSound (F z) D.Bundle) → (∀ z, PenFamily (G z)) →
    (∀ z, PenCokerOf (G z) (F z) d s) → O.Kept G

def Heat (Y : Tests T D.C) : Prop :=
  ∀ {S}, Eul.Batch S → O.Kept (fun _ => Y S)

def Stable [One Z'] (s : Z' → ℍ) : Prop :=
  ∀ {F z u}, O.Kept F → ‖s z‖ = 1 → u ∈ (F 1).dom →
    D.d ((F z).obj u) = D.d ((F 1).obj u)

end Oven

/-! ## 2. `Spectrum` with REAL `penGram` (`C12/Spectrum.lean`) -/

structure Spectrum (T : Tower) (D : Coh) (a : ℕ) where
  Shows : Pen T D.C → (ℕ → Fin a → ℍ) → Prop

namespace Spectrum

def matrix {a : ℕ} (s : Finset ℕ) (v : ℕ → Fin a → ℍ) : SeedEcTower.QMat ℕ (Fin a) :=
  SeedEcTower.QMat.of (fun i j => if i ∈ s then v i j else 0)
    ⟨s, Finset.univ, fun i _ h => by
      by_contra hc
      have : ¬ i ∈ s := fun hi => hc ⟨hi, Finset.mem_univ _⟩
      exact h (ite_eq_right this)⟩

variable {a : ℕ} {T : Tower} {D : Coh} (S : Spectrum T D a)

structure Laws [D.C.Linear SeedC03.KB] : Prop where
  family {F v} : S.Shows F v → PenFamily F
  axis {F v} : S.Shows F v → ∀ i ∈ F.supp, SeedEcTower.color i = .E
  rank {F v} : S.Shows F v → ∀ {u}, u ∈ F.dom → D.r (F.obj u) = 1
  neutral {F v} : S.Shows F v → D.Neutral (F.obj 0)
  semi {F v} : S.Shows F v → ∀ {u}, u ∈ F.dom →
    D.Semi (F.obj u) (Eul.hmatInner u (matrix F.supp v).cov)
  congr {F v w} : S.Shows F v → (∀ i ∈ F.supp, v i = w i) → S.Shows F w
  iso {F G v f} : S.Shows F v → F.Iso G f → PenFamily G → G.supp = F.supp → S.Shows G v
  prod {F G v} : S.Shows F v → S.Shows G v → Disjoint F.supp G.supp →
    S.Shows (penProd F G) v
  joint {F G H v} : S.Shows F v → S.Shows G v → penJoint H F G → PenFamily H →
    S.Shows H v
  slice {F v s} : S.Shows F v → s ⊆ F.supp → S.Shows (penSlice F s 0) v
  ren {F v s f} : S.Shows F v → (∀ i ∈ s, SeedEcTower.color i = .E) →
    (∀ i ∈ s, f i ∈ F.supp) → S.Shows (penRen F s f) (v ∘ f)
  of_one {F v} : penIsOne F → S.Shows F v
  exists_shows {s} : (∀ i ∈ s, SeedEcTower.color i = .E) → ∀ v, ∃ F, S.Shows F v ∧ F.supp = s

/-- `Spectrum.Calibrated` using FULL `penGram` (Euler polynomial interpolation + `Eul.Edge` probes)! -/
structure Calibrated (Y : Tests T D.C) : Prop where
  gram {F v} : S.Shows F v → penGram F Y D.d 0 = (matrix F.supp v).cov

end Spectrum

/-! ## 3. `BasisStage`, `Span`, `Launch`, `Calibration`, `BakeTheory`, `Synthesis` -/

structure BasisStage (T : Tower) (D : Coh) (a : ℕ) (I : Type) (Z' : Type*) where
  v : I → SeedC03.QCol (Fin a)
  F : I → Setting Z' → Pen T D.C

def BasisStage.read {T : Tower} {D : Coh} {a : ℕ} {I : Type} {Z' : Type*}
    (c : BasisStage T D a I Z') (s : Z' → ℍ) (i : I) (ρ : Setting Z') : SeedC03.QCol (Fin a) :=
  SeedC03.QMat.of (fun j _ => c.v i j () * ρ.val s)
    ⟨Finset.univ, Finset.univ, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩

def BasisStage.pair {T : Tower} {D : Coh} {a : ℕ} {I : Type} {Z' : Type*}
    (c : BasisStage T D a I Z') (i j : I) (ρ τ : Setting Z') : Pen T D.C :=
  penProd (c.F i ρ) (penRen (c.F j τ) {3} (Equiv.swap 1 3))

structure BasisStage.Good {T : Tower} {D : Coh} [D.C.Length] [D.C.Linear SeedC03.KB] {a : ℕ}
    {I : Type} [Fintype I] {Z' : Type*}
    (c : BasisStage T D a I Z') (s : Z' → ℍ) : Prop where
  basis : Function.Bijective fun x : I → ℝ => ∑ i, x i • c.v i
  family (i ρ) : PenFamily (c.F i ρ)
  supp (i ρ) : (c.F i ρ).supp = {1}
  neutral (i ρ) : D.Neutral ((c.F i ρ).obj 0)
  rk (i ρ) : penRk (c.F i ρ) = 1
  unary (i ρ) : D.d ((c.F i ρ).obj (SeedEcTower.HMat.diagId {1})) = (c.read s i ρ).cov.mat.tr
  sum (i j ρ τ) :
    D.d ((c.pair i j ρ τ).obj (SeedEcTower.QMat.unitRow 1 + SeedEcTower.QMat.unitRow 3).sq) =
      (c.read s i ρ + c.read s j τ).cov.mat.tr

structure BasisStage.Valid {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W V D : Coh} [W.Here] [V.Core] [D.Core] [D.C.Length] [D.C.Linear SeedC03.KB]
    {G : QGroup} {Φ : CoreAction W G} {F : W.Strong V} {L : Joint U V D}
    {T : Tower} {a : ℕ} {I : Type} [Fintype I]
    (c : BasisStage T D a I (ZSeq G ι)) (M : Diag.Rig F L Φ) : Prop where
  good : c.Good (fun z => zS (ZSeq.lim U z))
  bake_hor (i q) : Diag.BakeH F L (c.F i (.hor q))
  bake_vert (i q) : Diag.BakeV M (fun z => c.F i (.vert q z))

structure Span {Z' : Type 1} [One Z'] (s : Z' → ℍ) : Prop where
  one : s 1 = 1
  sum (q : ℍ) : ∃ n, ∃ z : Fin n → Z', (∀ i, ‖s (z i)‖ = 1) ∧ ∑ i, s (z i) = q

structure Launch {T : Tower} {D : Coh} [D.C.Length] [D.C.Linear SeedC03.KB] {a : ℕ} {Z' : Type 1} [One Z']
    (H : Oven T D PUnit) (V : Oven T D Z') (s : Z' → ℍ)
    {I : Type} [Fintype I] (c : BasisStage T D a I Z') : Prop where
  good : c.Good s
  hor (i q) : H.Kept (fun _ => c.F i (.hor q))
  vert (i q) : V.Kept (fun z => c.F i (.vert q z))

structure Spectrum.Vertical {T : Tower} {D : Coh} [D.C.Length] [D.C.Linear SeedC03.KB] {a : ℕ} {Z' : Type 1} [One Z']
    (S : Spectrum T D a) (V : Oven T D Z') (s : Z' → ℍ)
    (j : Fin a) (x : ℕ) (K : Z' → Pen T D.C) : Prop where
  kept : V.Kept K
  family (z) : PenFamily (K z)
  supp (z) : (K z).supp = {x}
  rank : penRk (K 1) = 1
  semi {u} : u ∈ (K 1).dom → D.Semi ((K 1).obj u) (u.diagonal x)
  mixed {F v y q} : S.Shows F v → F.supp = {y} → x ≠ y → v y = Pi.single j q →
    ∀ z, D.d ((penProd (K z) F).obj (SeedEcTower.QMat.unitRow x + SeedEcTower.QMat.unitRow y).sq) =
      ‖s z + q‖ ^ 2

structure Spectrum.Ground {T : Tower} {D : Coh} [D.C.Length] [D.C.Linear SeedC03.KB] {a : ℕ} {Z' : Type 1} [One Z']
    (S : Spectrum T D a) (H : Oven T D PUnit) (V : Oven T D Z') (s : Z' → ℍ) : Prop where
  hor {F v} : S.Shows F v → H.Kept (fun _ => F)
  vert (j : Fin a) {x} : SeedEcTower.color x = .E → ∃ K, S.Vertical V s j x K

def horizOven {ι : Type 1} [UPTheory] {U : Ultrafilter ι} {W D : Coh} [W.Here] [D.Core]
    (T : Tower) (L : Joint U W D) : Oven T D PUnit where
  Kept F := Diag.BakeH (Ultra.idCohStrong W) L (F PUnit.unit)

def vertOven {ι : Type 1} [UPTheory] {U : Ultrafilter ι} {W D : Coh} [W.Here] [D.Core]
    {L : Joint U W D} {G : QGroup} {Φ : CoreAction W G}
    (T : Tower) (M : Diag.Rig (Ultra.idCohStrong W) L Φ) :
    Oven T D (ZSeq G ι) where
  Kept F := Diag.BakeV M F

structure ReadyOvens {ι : Type 1} [UPTheory] {U : Ultrafilter ι}
    {W D : Coh} [W.Here] [D.Here] [D.Linear SeedC03.KB] {G : QGroup}
    (T : Tower) {L : Joint U W D} (i : L.Const) {Φ : CoreAction W G}
    (M : Diag.Rig (Ultra.idCohStrong W) L Φ) : Prop where
  hor : (horizOven T L).Laws
  vert : (vertOven T M).Laws
  heat_h (Y : Tests T (cohN W)) : (horizOven T L).Heat ((Y.push (cohNIncl W)).push i.c)
  heat_v (Y : Tests T (cohN W)) : (vertOven T M).Heat ((Y.push (cohNIncl W)).push i.c)
  stable : (vertOven T M).Stable (fun z => zS (ZSeq.lim U z))

class BakeTheory : Prop where
  ready [UPTheory] {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [D.Linear SeedC03.KB] {G : QGroup}
    (T : Tower) [T.Laws] {L : Joint U W D} [Shifted L] (i : L.Const)
    {Φ : CoreAction W G} [CoreOptimal Φ] (M : Diag.Rig (Ultra.idCohStrong W) L Φ) :
    ReadyOvens T i M

class Calibration : Prop where
  run [UPTheory] (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    {ι κ : Type 1} {U : Ultrafilter ι} {H : Ultrafilter κ} [FreeUl U] [FreeUl H]
    {W V D₀ D : Coh} [W.Here] [V.Here] [D₀.Here] [D.Here] [D.C.Length] [W.Scaled]
    [W.Linear SeedC03.KB] [V.Linear SeedC03.KB] [D₀.Linear SeedC03.KB] [D.Linear SeedC03.KB]
    {F : W.Strong V} [F.Here]
    {G : QGroup} {Φ : CoreAction W G} [CoreOptimal Φ]
    {L : Joint U V D₀} [Shifted L] (hl : L.Linear SeedC03.KB)
    {M : Joint H D₀ D} [Shifted M] (hm : M.Linear SeedC03.KB)
    {N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D} [Shifted N] (hn : N.Linear SeedC03.KB)
    {a : ℕ} {I : Type} [Fintype I]
    {c : CalBase T D₀ a I (ZSeq G ι)} {R₀ : Diag.Rig F L Φ} :
    Flatten Prod.mk (fun _ => V) (fun _ => L) M N → c.Valid R₀ →
    ∃ (R : Diag.Rig F N Φ) (b : BasisStage T D a I (ZSeq G (κ × ι))), b.Valid R

class Synthesis : Prop where
  build (T : Tower) [T.Laws] {D : Coh} [D.Core] [D.C.Length] [D.Metric] [D.Linear SeedC03.KB]
    {a : ℕ} (ha : 0 < a) {Z' : Type 1} [One Z'] {s : Z' → ℍ} (hs : Span s)
    {Y : Tests T (cohN D)} (hY : RadcomMegaC04C06.TestsGood Y)
    {H : Oven T D PUnit} (hHL : H.Laws) {V : Oven T D Z'} (hVL : V.Laws)
    (hH : H.Heat (Y.push (cohNIncl D))) (hV : V.Heat (Y.push (cohNIncl D)))
    (st : V.Stable s) {I : Type} [Fintype I] {c : BasisStage T D a I Z'}
    (hc : Launch H V s c) :
    ∃ S : Spectrum T D a, S.Laws ∧ S.Calibrated (Y.push (cohNIncl D)) ∧ S.Ground H V s

end C12

/-! ## 4. `Renew` (`C08/Extension/{Output,Input,Task}.lean`) -/

namespace Renew

structure Output (W D : Coh) (S : GoodSet) (G : QGroup) (T : Tower) where
  J : Pen T D.C
  renew : SeedEcTower.HMat ℕ → PhaseRF W S G → PhaseRF D S G
  pen : PhaseRF W S G → Box → Profile G → ℝ → Pen T D.C

structure Unary {D : Coh} [D.C.Linear SeedC03.KB] {T : Tower} (x : ℕ) (K : Pen T D.C) : Prop
    extends C12.PenFamily K where
  supp : K.supp = {x}

structure Output.Valid {W D : Coh} [W.Here] [D.Here] [D.C.Linear SeedC03.KB]
    {S : GoodSet} {G : QGroup} {T : Tower}
    (o : Output W D S G T) (i : W.Map D)
    (old : PhaseRF W S G → Prop) (new : PhaseRF D S G → Prop) (x : ℕ) : Prop where
  neutral : Unary x o.J
  event {u : SeedEcTower.HMat ℕ} (hu : u.Width {x}) :
    ∀ {F}, old F → new (o.renew u F) ∧ D.Neutral (o.J.obj u)
  pen {F} (hF : old F) {B : Box} {P : Profile G} (hb : P ≤ B.profile) (w : ℝ) :
    Unary x (o.pen F B P w)

structure Output.Mixes {W D : Coh} [D.Here] {S : GoodSet} {G : QGroup} {T : Tower}
    (o : Output W D S G T) (old : PhaseRF W S G → Prop)
    (x y : ℕ) (H : Pen T D.C) (g : Z G → ℝ) : Prop where
  eq {F} (hF : old F) {B : Box} {P : Profile G} (hb : P ≤ B.profile) (w : ℝ) :
    D.d ((penProd (o.pen F B P w) H).obj (SeedEcTower.QMat.unitRow x + SeedEcTower.QMat.unitRow y).sq) =
      D.d ((o.pen F B P w).obj 0) + F.fam.ρ * ∫ z, g z * P z ∂SeedC07.kappa G

structure VerticalInput {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W D : Coh} [W.Here] [D.Core] [D.C.Length] [D.C.Linear SeedC03.KB] {G : QGroup} {T : Tower}
    (L : Joint U W D) (Φ : CoreAction W G) (x : ℕ) (K : ZSeq G ι → Pen T D.C) : Prop where
  unary (z) : Unary x (K z)
  rank : C12.penRk (K 1) = 1
  semi {u : SeedEcTower.HMat ℕ} (hu : u.Width {x}) : D.Semi ((K 1).obj u) (u.diagonal x)
  bake : ∃ M : Diag.Rig (Ultra.idCohStrong W) L Φ, Diag.BakeV M K

structure PairInput {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W D : Coh} [W.Here] [D.Core] [D.C.Length] [D.C.Linear SeedC03.KB] {G : QGroup} {T : Tower}
    (L : Joint U W D) (x : ℕ) (K : ZSeq G ι → Pen T D.C)
    (y : ℕ) (H : Pen T D.C) (g : Z G → ℝ) : Prop where
  ne : x ≠ y
  color_eq : SeedEcTower.color x = SeedEcTower.color y
  unary : Unary y H
  rank : C12.penRk H = 1
  deg : D.d (H.obj 0) = 0
  cont : Continuous g
  mixed (z) :
    D.d ((penProd (K z) H).obj (SeedEcTower.QMat.unitRow x + SeedEcTower.QMat.unitRow y).sq) =
      g (ZSeq.lim U z)
  bake : Diag.BakeH (Ultra.idCohStrong W) L H

def Extension {ι : Type u} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    {W D : Coh} [W.Here] [D.Here] [D.C.Length] [D.C.Linear SeedC03.KB] {S : GoodSet} {G : QGroup}
    (T : Tower) (L : Joint U W D) (i : W.Map D) (Φ : CoreAction W G)
    (old : PhaseRF W S G → Prop) (new : PhaseRF D S G → Prop) : Prop :=
  ∀ {x K}, VerticalInput (T := T) L Φ x K →
    ∃ o : Output W D S G T, o.Valid i old new x ∧
      ∀ {y H g}, PairInput L x K y H g → o.Mixes old x y H g

class ExtensionTheory : Prop where
  extension [UPTheory] [EvalTheory] {ι : Type u} [Small.{1} ι]
    {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [D.C.Length] [W.Scaled] [D.Scaled] [W.TorComplete] [D.TorComplete]
    [D.Linear SeedC03.KB] (L : Joint U W D) (i : L.Const) [i.toMap.Here]
    {S : GoodSet} {G : QGroup} (R : Rotation (W.evalBase S) G)
    [CoreOptimal (RadcomC08Spine.rotor R).action] (pad : PadSupply (RadcomC08Spine.rotor R).action)
    (T : Tower) [T.Laws] :
    Extension T L i.toMap (RadcomC08Spine.rotor R).action
      (fun F => F.Ready R) (fun F => F.Ready (R.push i.toStrong))

end Renew

/-! ## 5. `C12.Spectrum.{Pairing, Aligned}`, `C12.Installer`, and `C12.Stage` -/

namespace C12

structure Spectrum.Pairing {a : ℕ} {T : Tower} {V D : Coh} [V.Here] [D.Here] [D.C.Linear SeedC03.KB]
    {P : GoodSet} {G : QGroup}
    (S : Spectrum T D a) (i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop)
    (j : Fin a) (x : ℕ) (o : Renew.Output V D P G T) : Prop where
  valid : o.Valid i old new x
  mixes {H v y} (k : Fin 4) :
    S.Shows H v → H.supp = {y} → v y = Pi.single j (qb k) → x ≠ y →
      o.Mixes old x y H (fun z => ‖zS z + qb k‖ ^ 2)

structure Spectrum.Aligned {a : ℕ} {T : Tower} {V D : Coh} [V.Here] [D.Here] [D.C.Linear SeedC03.KB]
    {P : GoodSet} {G : QGroup}
    (S : Spectrum T D a) (i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop) : Prop where
  axis (j : Fin a) {x} : SeedEcTower.color x = .E → ∃ o, S.Pairing i old new j x o

/-- FULL `C12.Installer` outputting REAL `MegaC14C15.Coh.Coords` (`C12/Install.lean`)! -/
class Installer : Prop where
  install [UPTheory] {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {V D₀ : Coh} [MegaC14C15.Coh.Coords V] [D₀.Here] [D₀.Linear SeedC03.KB]
    (L : Joint U V D₀) [Shifted L] (hl : L.Linear SeedC03.KB) :
    ∃ (H : Ultrafilter GoodSize) (_ : FreeUl H)
      (D : Coh) (_ : MegaC14C15.Coh.Coords D)
      (M : Joint H D₀ D)
      (N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D)
      (i : N.Const),
      IsGoodUl (fubiniOn H (fun _ => U) Prod.mk) ∧
      Shifted M ∧ M.Linear SeedC03.KB ∧
      Nonempty (Flatten Prod.mk (fun _ => V) (fun _ => L) M N) ∧
      N.Lines (fun _ => V.place none) (D.place none) ∧
      N.Linear SeedC03.KB ∧
      @MegaC14C15.Coh.MapCoords V D _ _ i.toMap

/-- FULL `C12.Stage` verbatim (`C12/Stage.lean`)! -/
class Stage : Prop where
  align [UPTheory] [EvalTheory]
    (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    {a : ℕ} (ha : 0 < a) {G : QGroup} (hG : G.Full)
    {W V D₀ D : Coh}
    [W.Here] [V.Here] [D₀.Here] [D.Here]
    [W.Linear SeedC03.KB] [V.Linear SeedC03.KB] [D₀.Linear SeedC03.KB] [D.Linear SeedC03.KB]
    [W.Scaled] [V.Scaled] [D.Scaled] [V.TorComplete] [D.TorComplete]
    {F : W.Strong V} [F.Here]
    {Φ : CoreAction W G} [CoreOptimal Φ]
    {P : GoodSet} (R : Rotation (V.evalBase P) G)
    [CoreOptimal (RadcomC08Spine.rotor R).action]
    (pad : PadSupply (RadcomC08Spine.rotor R).action)
    (pres : PreserveCore F Φ (RadcomC08Spine.rotor R).action)
    {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {L : Joint U V D₀} [Shifted L] (hl : L.Linear SeedC03.KB)
    {r : Diag.Rig F L Φ}
    {I : Type} [Fintype I] {c : CalBase T D₀ a I (ZSeq G ι)} (hc : c.Valid r)
    {H : Ultrafilter GoodSize} [FreeUl H]
    {M : Joint H D₀ D} [Shifted M] (hm : M.Linear SeedC03.KB)
    {N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D}
    (hlines : N.Lines (fun _ => V.place none) (D.place none))
    (hn : N.Linear SeedC03.KB)
    (ν : Flatten Prod.mk (fun _ => V) (fun _ => L) M N)
    (i : N.Const) [i.toMap.Here]
    {Y : Tests T (cohN V)} (hY : RadcomMegaC04C06.TestsGood Y) :
    ∃ S : Spectrum T D a, S.Laws ∧
      S.Calibrated ((Y.push (cohNIncl V)).push i.c) ∧
      S.Aligned i.toMap (fun G => G.Ready R) (fun G => G.Ready (R.push i.toStrong))

end C12

end Conjectures.Bsd.PatchC09C13Faithful
