import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosureExportRadcomC09c10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.BaseExt
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.LimitDiag
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13.Coords

/-!
C08, Split, Renew, PhaseV, and Tests extensions needed by C11, C12, and C13 stages.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C08/Section/OptimalDefs.lean, C08/Split/Defs.lean, C08/Persist/Defs.lean,
C08/Extension/{Input,Output,Task}.lean, C07/D/{Phase,Primed}.lean.
-/

noncomputable section
universe u

namespace Conjectures.Bsd.RadcomMegaC11C13

open Filter Set Topology MeasureTheory
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (GoodSet Box EvalTheory)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08 (Profile CoreAction PadSupply)
open Conjectures.Bsd.SeedC10C13 (ZSeq)
open Conjectures.Bsd.RadcomC09C10 (FreeUl)

/-! ## 1. CoreAction Scaling and Optimal (`C08/Section/OptimalDefs.lean`) -/

class CoreActionScaling {W : Coh} {G : QGroup} (Φ : CoreAction W G) : Prop where
  scale_orbit {A : W.C.Ob} {x : Z G → W.G.Cut} : Φ.Orbit A x → ∀ z : Z G, Φ.Orbit A (fun y => x (y * z))

class CoreActionOptimal {W : Coh} {G : QGroup} (Φ : CoreAction W G) : Prop
    extends Φ.Basic, CoreActionScaling Φ where
  ends {A : W.C.Ob} {a b : W.G.Cut} (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b)
    {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    (t : ℝ) :
    Φ.Code A (((W.D A).restrict (fun X => X ∈ Set.Icc a b)).PHi p t) ∧
    Φ.Code A (((W.D A).restrict (fun X => X ∈ Set.Icc a b)).PLo p t)

/-! ## 2. PreserveCore (`C08/Persist/Defs.lean`) -/

structure PreserveCore {G : QGroup} {W V : Coh} [W.Strict] [V.Strict]
    (F : Coh.Strong W V) (Φ : CoreAction W G) (Ψ : CoreAction V G) : Prop where
  orbit {A x} : Φ.Orbit A x → Ψ.Orbit (F.c.ob A) (fun z => F.g.cut (x z))
  core {A X} : Φ.Core A X → Ψ.Core (F.c.ob A) (F.g.cut X)
  code {A X} : Φ.Code A X → Ψ.Code (F.c.ob A) (F.g.cut X)
  tr {A X} : Φ.Core A X → ∀ z,
    Ψ.tr (F.c.ob A) (F.g.cut X) z = F.g.cut (Φ.tr A X z)

/-! ## 3. Label and RepSplitting (`C06/Split/Defs.lean`, `C08/Split/Defs.lean`) -/

structure SheetLabel {C : Sheet} [C.Length] [C.Ranked] [C.Tensor]
    (X : C.Ob) (G : Type) [TopologicalSpace G] [Group G] [MeasurableSpace G] where
  proj : Set G → C.Arr
  law : Measure G
  proj_on (E) : Arr.On (proj E) X X
  event (E : Set G) : C.Cut := (proj E).im

namespace SheetLabel

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor]
variable {X : C.Ob} {G : Type} [TopologicalSpace G] [Group G] [MeasurableSpace G]

def IsProd (L M N : SheetLabel X G) : Prop :=
  ∃ J : SheetLabel X (G × G),
    (∀ s, J.proj (Prod.fst ⁻¹' s) = L.proj s) ∧
    (∀ s, J.proj (Prod.snd ⁻¹' s) = M.proj s) ∧
    (∀ s, J.proj ((fun p : G × G => p.1 * p.2) ⁻¹' s) = N.proj s)

def IsCocycle (L : SheetLabel (X * X) G) : Prop :=
  ∃ J : SheetLabel (X * X * X) (G × G),
    (∀ s, J.proj (Prod.fst ⁻¹' s) = L.proj s * X.id) ∧
    (∀ s, J.proj (Prod.snd ⁻¹' s) = X.id * L.proj s)

def Splits (L : SheetLabel (X * X) G) (U : SheetLabel X G) : Prop :=
  ∃ J : SheetLabel (X * X) (G × G),
    (∀ s, J.proj (Prod.fst ⁻¹' s) = U.proj s * X.id) ∧
    (∀ s, J.proj (Prod.snd ⁻¹' s) = L.proj s) ∧
    (∀ s, J.proj ((fun p : G × G => p.1 * p.2) ⁻¹' s) = X.id * U.proj s)

end SheetLabel

class RepSplitting (C : Sheet) [C.Length] [C.Ranked] [C.Tensor] : Prop where
  splits {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ψ : G →* (V ≃ₗᵢ[ℝ] V)) (hc : ∀ v : V, Continuous fun g => ψ g v)
    (hinj : Function.Injective ψ)
    {X : C.Ob} (h : 0 < X.rk) (L : SheetLabel (X * X) G) (hL : L.IsCocycle) :
    ∃ U : SheetLabel X G, L.Splits U

/-! ## 4. Rotation rotor helper and Renew extension (`C08/Extension/*`) -/

structure Rotor (W : Coh) (G : QGroup) where
  base : EvalBase.{1}
  rotation : Rotation base G
  v : base.good → W.Place
  action : CoreAction W G

def mkRotor {W : Coh} [W.Here] {Ps : GoodSet} {G : QGroup} [EvalTheory]
    (R : Rotation (W.evalBase Ps) G) : Rotor W G :=
  { base := W.evalBase Ps
    rotation := R
    v := fun p => W.place (some p.val)
    action := ⟨fun A x => W.Neutral A ∧ (∀ z, W.Visible A (x z)) ∧
      Continuous x ∧ W.Cheap A Z.early x ∧
      (∀ z, len (x z) = len (x 1))⟩ }

structure CohTests (T : Tower) (C : Sheet) where
  fam : Finset ℕ → Pen T C

namespace CohTests

variable {T : Tower} {C D : Sheet}

def Good (Y : CohTests T C) : Prop :=
  ∀ s : Finset ℕ, (∀ i ∈ s, color i = .E) → (Y.fam s).supp = s

def push (Y : CohTests T C) (F : C.Map D) : CohTests T D where
  fam s :=
    { supp := (Y.fam s).supp
      dom := (Y.fam s).dom
      obj := fun u => F.ob ((Y.fam s).obj u)
      map := fun u v t => F.arr ((Y.fam s).map u v t)
      map_on := fun u v t =>
        ⟨(F.src_arr _).trans (congrArg F.ob ((Y.fam s).src_map u v t)),
         (F.tgt_arr _).trans (congrArg F.ob ((Y.fam s).tgt_map u v t))⟩ }

end CohTests

namespace Renew

structure Output (V D : Coh) [V.Here] [D.Here]
    (P : GoodSet) (G : QGroup) (T : Tower) where
  J : Pen T D.C
  renew : HMat ℕ → PhaseRF V P G → PhaseRF D P G
  pen : PhaseRF V P G → Box → Profile G → ℝ → Pen T D.C

def Output.Valid {V D : Coh} [V.Here] [D.Here] [D.C.Linear KB]
    {P : GoodSet} {G : QGroup} {T : Tower}
    (o : Output V D P G T) (_i : V.Map D)
    (old : PhaseRF V P G → Prop) (new : PhaseRF D P G → Prop) (x : ℕ) : Prop :=
  PenX.Family o.J ∧ o.J.supp = {x} ∧
  (∀ {u : HMat ℕ}, u.Width {x} →
    D.Neutral (o.J.obj u) ∧ D.r (o.J.obj u) = 1 ∧
    (∀ {F : PhaseRF V P G}, old F → new (o.renew u F) ∧ (o.renew u F).fam.ρ = F.fam.ρ)) ∧
  (∀ {F : PhaseRF V P G}, old F → ∀ {B : Box} {Q : Profile G}, F.Test Q →
    ∀ w : ℝ, (o.pen F B Q w).supp = {x} ∧
      ∀ {u : HMat ℕ}, u.Width {x} → D.Bundle ((o.pen F B Q w).obj u))

def Output.Mixes {V D : Coh} [V.Here] [D.Here]
    {P : GoodSet} {G : QGroup} {T : Tower}
    (o : Output V D P G T) (old : PhaseRF V P G → Prop)
    (x y : ℕ) (H : Pen T D.C) (g : Z G → ℝ) : Prop :=
  ∀ {F : PhaseRF V P G}, old F → ∀ {B : Box} {Q : Profile G}, F.Test Q →
    (∀ z, Q z ≤ B.profile z) → ∀ w : ℝ,
      D.d ((PenX.prod (o.pen F B Q w) H).obj (QMat.unitRow x + QMat.unitRow y).sq) =
        D.d ((o.pen F B Q w).obj 0) + F.fam.ρ * ∫ z, g z * Q z ∂(kappa G)

end Renew

/-! ## 5. PhaseV and PrimedAll (`C07/D/Phase.lean`, `C07/D/Primed.lean`) -/

structure PhaseV (T : Tower) (W : Coh) [CohCoords W]
    (P : GoodSet) (G : QGroup) [EvalTheory] where
  phase : HMat ℕ → PhaseRF W P G
  rho : ℝ
  rho_pos : 0 < rho

namespace PhaseV

structure Axes (y : Finset ℕ) : Prop where
  nonempty : y.Nonempty
  mod : ∀ i ∈ y, i % 8 = 4

structure Primed {T : Tower} {W : Coh} [CohCoords W]
    {P : GoodSet} [CohRRegular W P] {G : QGroup} [EvalTheory]
    (v : PhaseV T W P G) (y : Finset ℕ) (K : ℝ)
    (R : Rotation (W.evalBase P) G) (Y : CohTests T W.C) : Prop where
  good_bound : 0 < K
  axes : Axes y
  ready : ∀ ⦃A : HMat ℕ⦄, A.Width y → A.PosDefOn y → (v.phase A).Ready R
  tests_good : Y.Good

structure PrimedAll {T : Tower} {W : Coh} [CohCoords W]
    {P : GoodSet} [CohRRegular W P] {G : QGroup} [EvalTheory]
    (Y : CohTests T W.C) (K : ℝ) (R : Rotation (W.evalBase P) G) : Prop where
  good : Y.Good
  primed ⦃y : Finset ℕ⦄ : Axes y → ∃ v : PhaseV T W P G, Primed v y K R Y

end PhaseV

end Conjectures.Bsd.RadcomMegaC11C13
