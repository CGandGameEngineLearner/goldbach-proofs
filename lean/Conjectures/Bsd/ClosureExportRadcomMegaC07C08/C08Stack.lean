import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.C08Core

/-!
Faithful plain signature export for:
- `C08.AlgebraTheory` (`C08/Diagonal/AlgebraTask.lean`)
- `C08.SectionTheory` (`C08/Section/Task.lean`)
- `C08.RectangleTheory` (`C08/Diagonal/RectTask.lean`)
- `C08.StarTheory` (`C08/Diagonal/StarTask.lean`)
- `C08.PriceTheory` (`C08/Diagonal/PriceTask.lean`)
- `C08.PadTheory` (`C08/Core/Pads.lean`; distinct from `Diag.PadTheory`)
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter Set Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC08Spine

universe u

/-! ## 1. `C08.AlgebraTheory` -/

structure DiagAlgebra {W : Coh} {G : QGroup} (T S : Kernel W G) : Prop where
  diag_le (P : Profile G) :
    KernelExt.diag T S P ≤ (W.η.ob (T.obj * S.obj)).full
  diag_zero :
    KernelExt.diag T S 0 = (W.η.ob (T.obj * S.obj)).full
  swap (P : Profile G) :
    ((W.η.ob T.obj).swap (W.η.ob S.obj)).map (KernelExt.diag T S P) =
      KernelExt.diag S T P.rev
  tendsto {p : ℕ → Profile G} {P : Profile G} (hp : ∀ n, (p n).Lsc)
      (hm : Monotone p) (hl : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (P z))) :
    Tendsto (fun n => KernelExt.diag T S (p n)) atTop (𝓝 (KernelExt.diag T S P))
  map_left {T' : Kernel W G} (hT' : T'.Basic) {f : W.G.Arr}
      (hf : Arr.On f (W.η.ob T.obj) (W.η.ob T'.obj))
      (hk : ∀ P, f.map (T.ker P) ≤ T'.ker P) (P : Profile G) :
    (f * (W.η.ob S.obj).id).map (KernelExt.diag T S P) ≤ KernelExt.diag T' S P
  comap_left {T' : Kernel W G} (hT' : T'.Basic) {f : W.G.Arr}
      (hf : Arr.On f (W.η.ob T.obj) (W.η.ob T'.obj))
      (hk : ∀ P, f.comap (T'.ker P) = T.ker P) (P : Profile G) :
    (f * (W.η.ob S.obj).id).comap (KernelExt.diag T' S P) = KernelExt.diag T S P
  map_iso {T' S' : Kernel W G} (hT' : T'.Basic) (hS' : S'.Basic) {f g : W.G.Arr}
      (hf : Arr.On f (W.η.ob T.obj) (W.η.ob T'.obj)) (hi : f.Iso)
      (hk : ∀ P, f.map (T.ker P) = T'.ker P)
      (hg : Arr.On g (W.η.ob S.obj) (W.η.ob S'.obj)) (hj : g.Iso)
      (hl : ∀ P, g.map (S.ker P) = S'.ker P) (P : Profile G) :
    (f * g).map (KernelExt.diag T S P) = KernelExt.diag T' S' P
  amplify (A : W.C.Ob) (P : Profile G) :
    KernelExt.diag (KernelExt.amplify T A) S P = (W.η.ob A).full * KernelExt.diag T S P

class AlgebraTheory : Prop where
  diag_algebra {W : Coh} [W.Strict] [W.Metric] {G : QGroup}
    {T S : Kernel W G} : T.Basic → S.Basic → DiagAlgebra T S

/-! ## 2. `C08.SectionTheory` -/

structure Sections {W : Coh} {G : QGroup} (R : Rotor W G) : Prop where
  le_gamma_iff {T : Kernel W G} {A : W.C.Ob} {X U : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) :
    U ≤ KernelExt.gamma T R A X ↔ KernelExt.Pass T R A X U
  clear_gamma {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) :
    W.Clear (T.obj * A) (KernelExt.gamma T R A X)
  len_gamma {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) :
    len (KernelExt.gamma T R A X) = T.ρ * cohCap W A X T.width
  len_masked {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) (M : Profile G) :
    len (KernelExt.masked T R A X M) = T.ρ * cohCap W A X (T.width - M.mass)
  uniform_masked {A : W.C.Ob} {X : W.G.Cut}
    (hX : R.action.Core A X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃T : Kernel W G⦄, T.Input R →
        ∀ (M : Profile G) ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
          gap (KernelExt.masked T R A X M)
            (cohCyl W T.obj A (T.ker (M + P)) (R.action.tr A X y)) ≤
            T.ρ * P.mass * ε

structure SectionFun {W : Coh} {G : QGroup} (R : Rotor W G) : Prop where
  gamma_mono {T : Kernel W G} {A : W.C.Ob} {X Y : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X)
    (hY : R.action.Core A Y) (h : X ≤ Y) :
    KernelExt.gamma T R A X ≤ KernelExt.gamma T R A Y
  gamma_inf {T : Kernel W G} {A : W.C.Ob} {X Y : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) (hY : R.action.Core A Y) :
    KernelExt.gamma T R A (X ⊓ Y) =
      KernelExt.gamma T R A X ⊓ KernelExt.gamma T R A Y
  gamma_mul_full {T : Kernel W G} {A B : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X) (hB : W.Neutral B) :
    KernelExt.gamma T R (A * B) (X * (W.η.ob B).full) =
      KernelExt.gamma T R A X * (W.η.ob B).full
  gamma_clear {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : W.Clear A X) :
    KernelExt.gamma T R A X = (W.η.ob T.obj).full * X
  gamma_comap {T : Kernel W G} {A B : W.C.Ob} {Y : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hA : W.Neutral A)
    (hY : R.action.Core B Y) (hf : W.Integral A B f) :
    KernelExt.gamma T R A (f.comap Y) =
      ((W.η.ob T.obj).id * f).comap (KernelExt.gamma T R B Y)
  map_gamma_le {T : Kernel W G} {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hX : R.action.Core A X)
    (hY : R.action.Core B Y) (hf : W.Integral A B f) (h : f.map X ≤ Y) :
    ((W.η.ob T.obj).id * f).map (KernelExt.gamma T R A X) ≤
      KernelExt.gamma T R B Y
  gamma_amplify {T : Kernel W G} {A B : W.C.Ob} {X : W.G.Cut}
    (hT : T.Input R) (hX : R.action.Core A X)
    (hB : W.Neutral B) (hBr : 0 < W.r B) :
    KernelExt.gamma (KernelExt.amplify T B) R A X =
      (W.η.ob B).full * KernelExt.gamma T R A X
  map_kernel_gamma_le {T S : Kernel W G} {A : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hS : S.Input R) (hX : R.action.Core A X)
    (hf : Arr.On f (W.η.ob T.obj) (W.η.ob S.obj)) {δ : ℝ} (hδ : 0 < δ)
    (hker : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ → f.map (T.ker P) ≤ S.ker P) :
    (f * (W.η.ob A).id).map (KernelExt.gamma T R A X) ≤ KernelExt.gamma S R A X
  gamma_eq_kernel_comap {T S : Kernel W G} {A : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}
    (hT : T.Input R) (hS : S.Input R) (hX : R.action.Core A X)
    (hf : Arr.On f (W.η.ob T.obj) (W.η.ob S.obj)) {δ : ℝ} (hδ : 0 < δ)
    (hker : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ → T.ker P = f.comap (S.ker P)) :
    KernelExt.gamma T R A X = (f * (W.η.ob A).id).comap (KernelExt.gamma S R A X)

class SectionTheory : Prop where
  capScaling {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] : CoreActionExt.CapScaling R.action
  scaling {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] : Scaling R.action
  sections {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] : Sections R
  sectionFun {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] : SectionFun R

/-! ## 3. `C08.RectangleTheory` -/

structure RectangleSpec {W : Coh} {G : QGroup} (R : Rotor W G) : Prop where
  clear_diag {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R) (P : Profile G) :
    W.Clear (T.obj * S.obj) (KernelExt.diag T S P)
  increment {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R)
      {P F H : Profile G} (h : P.Rect F H) (M N : Profile G) :
    KernelExt.diag T S P ⊓ (T.ker M * S.ker N) ≤
      KernelExt.rect T S (M + F) (N + H)
  cutter {P Q : Profile G} (hP : P.Lsc) (hQ : Q.Lsc) (h : Q.CompactlyBelow P) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {T S : Kernel W G}, KernelExt.Normal T R → S.Input R →
      ∀ {E : Profile G}, E.Lsc → E.ThinAt 1 δ → ∀ z : Z G,
        let U := KernelExt.rect T S (E.rt z) (P.rt z)
        cohCapAt W z.R (T.obj * S.obj) (U ⊓ KernelExt.diag T S Q) E.comass =
          cohCapAt W z.R (T.obj * S.obj) U E.comass

class RectangleTheory : Prop where
  spec {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] : RectangleSpec R

/-! ## 4. `C08.StarTheory` -/

structure StarSpec {W : Coh} {G : QGroup} (T : Kernel W G) (R : Rotor W G) : Prop where
  late {L : Profile G} (hL : L.Lsc) (hr : W.Reg T.obj (T.ker L))
      {ι : Type u} [Finite ι] {N : KNet W G ι}
      (hN : N.Input R) {P : ι → Profile G} (hP : ∀ i, (P i).Lsc) :
    Tendsto
      (fun n : ℝ => cohCapAt W (Z.tau n : Z G).R N.obj (N.kernel P (Z.tau n))
        (len (T.ker L)))
      atTop (𝓝 (len (N.diag T (T.ker L) P)))
  clear {ι : Type u} [Finite ι] {N : KNet W G ι}
      (hN : N.Input R) (hc : N.Clear)
      {P : ι → Profile G} (hP : ∀ i, (P i).Lsc) (z : Z G) :
    cohCapAt W z.R N.obj (N.kernel P z) T.width =
      len (N.diag T (W.η.ob T.obj).full P)
  uniform {ι : Type u} [Finite ι] {P Q : ι → Profile G}
      (hP : ∀ i, (P i).Lsc) (hQ : ∀ i, (Q i).Lsc)
      (hpq : ∀ i, (Q i).CompactlyBelow (P i))
      {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ {N : KNet W G ι}, N.Input R → W.Neutral N.obj →
        (∀ i, W.Neutral (N.side i)) → ∀ z : Z G,
        let E := ε * len N.mask - A * (W.deg N.obj N.mask / z.R)
        cohCapAt W z.R N.obj (N.kernel P z) T.width ≤
          len (N.diag T (W.η.ob T.obj).full Q) + E ∧
        len (N.diag T (W.η.ob T.obj).full P) ≤
          cohCapAt W z.R N.obj (N.kernel Q z) T.width + E

class StarTheory : Prop where
  spec {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    {R : Rotor W G} [R.Law] [HasTapes R]
    {T : Kernel W G} : KernelExt.Normal T R → StarSpec.{u} T R

/-! ## 5. `C08.PriceTheory` -/

structure PriceSpec {W : Coh} {G : QGroup} (R : Rotor W G) : Prop where
  len_diag {T S : Kernel W G} (hT : T.Input R) (hS : S.Input R)
      {P : Profile G} (hP : P.Lsc) :
    len (KernelExt.diag T S P) = T.ρ * cohCap W S.obj (S.ker P) T.width
  cost {T : Kernel W G} (hT : T.Input R) {P : Profile G} (hP : P.Lsc)
      {w : ℝ} (hw : T.width = max w 0) :
    T.cost P = (price R).cost w P
  basic : KernelPriceBasic (price R)
  lsc (w : ℝ) : LowerSemicontinuous ((price R).cost w)

class PriceTheory : Prop where
  spec {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] : PriceSpec R

/-! ## 6. `C08.PadTheory` (`C08/Core/Pads.lean`; distinct from `Diag.PadTheory`) -/

class PadTheory : Prop where
  padSupply {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G)
    [R.Law] [HasTapes R] [Scaling R.action] :
    PadSupply R.action

end Conjectures.Bsd.RadcomMegaC07C08
