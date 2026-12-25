import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

/-!
Pure signature-only interfaces for WeakBSD Lower Wave E Part 1:
- Task 1: `PaddedExtensionCouplingTheory` (`C05/Coupling/{Padded,Theorem}`)
- Task 2: `DiagonalChartReflectionTheory` (`C06/Diagonal/Chart`)
- Task 3: `DiagonalFirstCouplingTheory` (`C06/Diagonal/Services`)
- Task 4: `DiagonalSecondTransferTheory` (`C06/Diagonal/Services`)

Reuses `SeedC03`, `SeedC04`, `SeedC05`, `SeedC06`, `C06StageSig`, `RadcomMegaC04C06`,
and `RadcomMegaC07C08.{FreeUl, UPP}` verbatim with zero duplicate declarations.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.LowerWaveEV1

open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC05
open Conjectures.Bsd.SeedC06
open Conjectures.Bsd.RadcomMegaC07C08

/-- Constant-sequence diagonal functor into `UPP.upSheet U (fun _ => C)`. -/
def upConstMap {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (C : Sheet) [C.Length] : C.Map (UPP.upSheet U (fun _ => C)) where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := (UPP.model U (fun _ => C)).data.ob (fun _ => X)
  arr f := (UPP.model U (fun _ => C)).data.arr (fun _ => f)
  src_arr f := (UPP.model U (fun _ => C)).data.src_arr (fun _ => f)
  tgt_arr f := (UPP.model U (fun _ => C)).data.tgt_arr (fun _ => f)
  arr_id' X _ := (UPP.model U (fun _ => C)).data.arr_id ⟨X.rk, Eventually.of_forall fun _ => le_rfl⟩
  arr_add' f g _ _ _ := (UPP.model U (fun _ => C)).data.arr_add
    ⟨⟨f.src.rk, Eventually.of_forall fun _ => le_rfl⟩, ⟨f.tgt.rk, Eventually.of_forall fun _ => le_rfl⟩⟩
    ⟨⟨g.src.rk, Eventually.of_forall fun _ => le_rfl⟩, ⟨g.tgt.rk, Eventually.of_forall fun _ => le_rfl⟩⟩
  arr_comp' g f _ _ _ _ := (UPP.model U (fun _ => C)).data.arr_comp
    ⟨⟨g.src.rk, Eventually.of_forall fun _ => le_rfl⟩, ⟨g.tgt.rk, Eventually.of_forall fun _ => le_rfl⟩⟩
    ⟨⟨f.src.rk, Eventually.of_forall fun _ => le_rfl⟩, ⟨f.tgt.rk, Eventually.of_forall fun _ => le_rfl⟩⟩

/-! ## Task 1: Padded Coupling Extension (`C05/Coupling/{Padded,Theorem}`) -/

/-- Coupled laws on pair axes with markers on true-kind axes (`C05/Coupling/Padded`). -/
abbrev PaddedCoupledLaws {T : SeedC06.Tower} {C : Sheet} [C.Tensor] [C.Linear KB]
    (W : SeedC06.Padded T C) (k : Kinds) (p : Pairs) (b : ℕ) (Y : TensorWalls C) : Prop :=
  W.Laws p.pad (fun s => k.dom (p.axes b ∪ s) false) (fun s => k.dom s false)
    (fun s => k.Allows (p.axes b ∪ s)) Y

/-- Rescaled rank-limit data for coupled padded systems (`C05/Coupling/Padded`). -/
structure PaddedCoupledLimit {T : SeedC06.Tower} {C : Sheet}
    [C.Tensor] [C.Linear KB] [C.Length]
    (W : ℕ → SeedC06.Padded T C) (k : Kinds) (p : Pairs) (b : ℕ)
    (Y : TensorWalls C) (U : Ultrafilter ℕ) (r : ℕ → ℝ) (c : ℝ) : Prop where
  laws (n : ℕ) : PaddedCoupledLaws (W n) k p b Y
  pos : 0 < c
  scale (n : ℕ) : 0 < r n
  tendsto {s : Finset ℕ} {A : SeedC03.HMat ℕ} :
    s ⊆ p.pad → k.Valid (p.axes b ∪ s) false A →
    Tendsto (fun n => r n * ((W n).X s A).rk) U
      (nhds (((A + c • p.form b).restr (p.axes b ∪ s)).detP))

/-- Extension existence in a free rank ultrapower (`C05/Coupling/Theorem`). -/
class PaddedExtensionCouplingTheory : Prop where
  extension [UPTheory] (T : SeedC06.Tower) [T.Laws]
    {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor]
    [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB]
    {Y : TensorWalls C} {pool : Set ℕ} {D₀ : ℕ → ℕ}
    (hsep : Sep.CatSep D₀ C)
    (hstd : Y.IsStd pool false)
    (htri : Y.Triangle pool)
    {z p : Finset ℕ} {c : SeedC03.Color}
    (hz : ↑z ⊆ pool) (hp : ↑p ⊆ pool)
    (hd : Disjoint z p) (hb : 2 ≤ z.card)
    (hc : ∀ i ∈ z, SeedC03.color i = c)
    (hinf : {i ∈ pool | SeedC03.color i = c}.Infinite) :
    ∃ U : Ultrafilter ℕ, FreeUl U ∧
      ∃ (_ : (UPP.upSheet U (fun _ => C)).Linear KB)
        (W : SeedC06.Padded T (UPP.upSheet U (fun _ => C))),
        letI : (UPP.upSheet U (fun _ => C)).Tensor := UPP.instUPTensor
        W.IsExtension z p (Y.map (upConstMap U C))

/-! ## Task 2: Diagonal Chart Reflection (`C06/Diagonal/Chart`) -/

/-- Collapse matrix onto non-left axes (`C06/Diagonal/Chart`). -/
def chartFold (g : Diagonal.Chart) : SeedC03.QMat ℕ ℕ :=
  g.P.adj + SeedC03.QMat.diagId g.env

/-- Joint reflection taking left basis rows to right minus left (`C06/Diagonal/Chart`). -/
def chartRefl (g : Diagonal.Chart) : SeedC03.QMat ℕ ℕ :=
  chartFold g - SeedC03.QMat.diagId g.l

/-- Difference row along which diagonal widths freeze (`C06/Diagonal/Chart`). -/
def chartDelta (g : Diagonal.Chart) (i : ℕ) : SeedC03.QRow ℕ :=
  SeedC03.QMat.unitRow i * chartRefl g

/-- Determinant, peeling, and coordinate-profile laws for `SeedC06.Diagonal.Chart`. -/
class DiagonalChartReflectionTheory : Prop where
  pairable_chart {l r t : Finset ℕ} :
    Diagonal.Pairable l r → r ⊆ t → Disjoint l t →
    ∃ g : Diagonal.Chart, g.l = l ∧ g.r = r ∧ g.env = t
  mul_fold (g : Diagonal.Chart) {κ : Type} {v : SeedC03.QMat κ ℕ} :
    v.Cols g.env → v * chartFold g = v
  p_mul_fold (g : Diagonal.Chart) :
    g.P * chartFold g = SeedC03.QMat.diagId g.r
  delta_invol (g : Diagonal.Chart) {i : ℕ} :
    i ∈ g.l → chartDelta g i * chartRefl g = SeedC03.QMat.unitRow i
  delta_ray (g : Diagonal.Chart) {i : ℕ} :
    i ∈ g.l → (WallDom.rat (g.l ∪ g.r)).Ray (chartDelta g i)
  det_pull_refl (g : Diagonal.Chart) {p : Finset ℕ} {A : SeedC03.HMat ℕ} :
    g.Scope p → A.On (g.l ∪ p) →
    ((A.pull (chartRefl g)).restr (g.l ∪ p)).detP = (A.restr (g.l ∪ p)).detP
  thin_back_det_zero (g : Diagonal.Chart) {i : ℕ} {A b : SeedC03.HMat ℕ}
    {s : Finset ℕ} (n : ℕ) :
    i ∈ g.l → i ∈ s → A.On g.env → b.On g.env →
    ((b + (Diagonal.thin g.l n + A - Diagonal.eps n • (chartDelta g i).sq).pull
      (chartRefl g)).restr s).detP = 0
  coord_profile_det {s : Finset ℕ} {i : ℕ} :
    i ∈ s → ∀ A : SeedC03.HMat ℕ,
    ∃ a : ℝ, ∀ t : ℝ,
      ((A + t • (SeedC03.QMat.unitRow i).sq).restr s).detP =
        (A.restr (s.erase i)).detP * max (a + t) 0

/-! ## Task 3: First Diagonal Coupling (`C06/Diagonal/Services`) -/

/-- Laws of a marker action on block `s` over a wall system on `p`. -/
structure DiagActs {T : SeedC06.Tower} {C : Sheet} [C.Linear KB]
    (p s : Finset ℕ) (W : WallRep C ℤ) (m : MarkMap T C) : Prop where
  laws : W.MarkLaws (WallDom.rat p) (WallDom.rat s).Valid m
  linear : W.MarkLinear (WallDom.rat p) m
  cover : W.MarkCover (WallDom.rat p) (WallDom.rat s).Valid m

/-- Tensor a wall system on the left by a spectator object. -/
def diagTensor {C : Sheet} [C.Tensor] (S : C.Ob) (W : WallRep C ℤ) : WallRep C ℤ where
  X A := S * W.X A
  d p A := S.id * W.d p A

/-- Spectator and markers on main and trailing blocks compatible with splitting. -/
structure DiagSpectator {T : SeedC06.Tower} {C : Sheet}
    [C.Length] [C.Tensor] [C.Linear KB]
    (r t : Finset ℕ) (Y : TensorWalls C) (S : C.Ob) (m n : MarkMap T C) : Prop where
  rk : S.rk = 1
  short : DiagActs r r (diagTensor S (Y.wall r)) m
  long : DiagActs (r ∪ t) r (diagTensor S (Y.wall (r ∪ t))) n
  split {A B H : SeedC03.HMat ℕ} {u : T.A} :
    (WallDom.rat r).Valid A → (WallDom.rat t).Valid B → (WallDom.rat r).Valid H →
    u ∈ T.H H →
    (S.id * Y.mul r t (A + H) B).comp (m H A u * (Y.X t B).id) =
      (n H (A + B) u).comp (S.id * Y.mul r t A B)

/-- Existence of a coupled spectator in a free rank ultrapower. -/
def HasDiagSpectator [UPTheory] {C : Sheet}
    [C.Length] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Ab] [C.Linear KB]
    (T : SeedC06.Tower) (r t : Finset ℕ) (Y : TensorWalls C) : Prop :=
  ∃ U : Ultrafilter (ℕ × ℕ), FreeUl U ∧
  ∃ (_ : (UPP.upSheet U (fun _ => C)).Linear KB)
    (S : (UPP.upSheet U (fun _ => C)).Ob) (m n : MarkMap T (UPP.upSheet U (fun _ => C))),
    letI : (UPP.upSheet U (fun _ => C)).Tensor := UPP.instUPTensor
    DiagSpectator r t (Y.map (upConstMap U C)) S m n

/-- First diagonal coupling theorem (`C06/Diagonal/Services.First`). -/
class DiagonalFirstCouplingTheory : Prop where
  transfer [UPTheory] {T : SeedC06.Tower} [T.Laws]
    {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor]
    [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB]
    {l r t : Finset ℕ} {Y : TensorWalls C} {pool : Set ℕ}
    {U : Ultrafilter ℕ}
    [linU : (UPP.upSheet U (fun _ => C)).Linear KB]
    {W : SeedC06.Padded T (UPP.upSheet U (fun _ => C))} :
    Diagonal.Pairable l r → Disjoint l t → Disjoint r t →
    ↑(r ∪ t) ⊆ pool → Y.IsStd pool false →
    (letI : (UPP.upSheet U (fun _ => C)).Tensor := UPP.instUPTensor
     W.IsExtension l (r ∪ t) (Y.map (upConstMap U C))) →
    HasDiagSpectator T r t Y

/-! ## Task 4: Second Diagonal Transfer (`C06/Diagonal/Services`) -/

/-- Narrow rank-ultrapower limit along `Diagonal.thin l` (`C06/Diagonal/Services`). -/
def diagNarrow [UPTheory] {C : Sheet} [C.Length]
    (U : Ultrafilter ℕ) (l : Finset ℕ) (W : ℕ → WallRep C ℤ) :
    WallRep (UPP.upSheet U (fun _ => C)) ℤ where
  X A := (UPP.model U (fun _ => C)).data.ob (fun i => (W i).X (Diagonal.thin l i + A))
  d p A := (UPP.model U (fun _ => C)).data.arr (fun i => (W i).d p (Diagonal.thin l i + A))

/-- Translated standard wall system (`C06/Diagonal/Services.Shifted`). -/
structure DiagShifted {D : Sheet} [D.Length]
    (N : WallRep D ℤ) (p : Finset ℕ) (c : ℝ) (b : SeedC03.HMat ℕ) : Prop where
  laws : N.Laws (WallDom.rat p)
  cover : N.Cover (WallDom.rat p)
  rk {A : SeedC03.HMat ℕ} : (WallDom.rat p).Valid A → (N.X A).rk = c * ((b + A).restr p).detP

/-- Compatibility between a functor and its rank-ultrapower lift (`C06/Diagonal/Services.Lift`). -/
structure DiagLift [UPTheory] {C D : Sheet} [C.Length] [D.Length]
    (U : Ultrafilter ℕ) (F : C.Map D)
    (G : (UPP.upSheet U (fun _ => C)).Map (UPP.upSheet U (fun _ => D))) : Prop where
  fits {X : ℕ → C.Ob} : UP.Fits U X → UP.Fits U (fun i => F.ob (X i))
  ob {X : ℕ → C.Ob} : UP.Fits U X →
    G.ob ((UPP.model U (fun _ => C)).data.ob X) =
      (UPP.model U (fun _ => D)).data.ob (fun i => F.ob (X i))
  arr {f : ℕ → C.Arr} : UP.FitsArr U f →
    G.arr ((UPP.model U (fun _ => C)).data.arr f) =
      (UPP.model U (fun _ => D)).data.arr (fun i => F.arr (f i))

/-- Transferred marker preserving images of translated wall systems (`C06/Diagonal/Services.Transfer`). -/
structure DiagTransfer [UPTheory] {T : SeedC06.Tower} {C : Sheet}
    [C.Length] [C.Ab] [C.Linear KB]
    (U : Ultrafilter ℕ)
    [(UPP.upSheet U (fun _ => C)).Linear KB]
    (l r : Finset ℕ)
    (W : ℕ → WallRep C ℤ) (m : ℕ → MarkMap T C)
    (n : MarkMap T (UPP.upSheet U (fun _ => C))) : Prop where
  acts : DiagActs r r (diagNarrow U l W) n
  preserves {D : Sheet} [D.Length] [D.Ranked] [D.Ab]
    (F : C.Map D) [F.Total] [F.PP]
    (G : (UPP.upSheet U (fun _ => C)).Map (UPP.upSheet U (fun _ => D)))
    (lift : DiagLift U F G)
    {b : SeedC03.HMat ℕ} (hb : (WallDom.rat r).Valid b) {c : ℝ} (hc : 0 ≤ c)
    {N : ℕ → WallRep D ℤ} (std : ∀ i, DiagShifted (N i) (l ∪ r) (Diagonal.scale l i * c) b)
    {f : ℕ → SeedC03.HMat ℕ → D.Arr}
    (hom : ∀ i, (N i).Hom (WallDom.rat (l ∪ r))
      ⟨fun A => F.ob ((W i).X A), fun p A => F.arr ((W i).d p A)⟩ (f i))
    (kept : ∀ i ⦃A H : SeedC03.HMat ℕ⦄ ⦃u : T.A⦄,
      (WallDom.rat r).Valid A → (WallDom.rat l).Valid H → u ∈ T.H H →
      (F.arr (m i H (Diagonal.thin l i + A) u)).map (f i (Diagonal.thin l i + A)).im ≤
        (f i (Diagonal.thin l i + A + H)).im)
    {A H : SeedC03.HMat ℕ} {u : T.A} :
    (WallDom.rat r).Valid A → (WallDom.rat r).Valid H → u ∈ T.H H →
    (G.arr (n H A u)).map
      ((UPP.model U (fun _ => D)).data.cut (fun i => (f i (Diagonal.thin l i + A)).im)) ≤
      (UPP.model U (fun _ => D)).data.cut (fun i => (f i (Diagonal.thin l i + (A + H))).im)

/-- Second diagonal transfer theorem (`C06/Diagonal/Services.Second`). -/
class DiagonalSecondTransferTheory : Prop where
  transfer [UPTheory] {T : SeedC06.Tower} [T.Laws]
    {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Linear KB]
    (U : Ultrafilter ℕ) [FreeUl U]
    [(UPP.upSheet U (fun _ => C)).Linear KB] {l r : Finset ℕ}
    {W : ℕ → WallRep C ℤ} {m : ℕ → MarkMap T C} :
    Diagonal.Pairable l r → (∀ i, (W i).IsRat (l ∪ r) (Diagonal.scale l i)) →
    (∀ i, DiagActs (l ∪ r) l (W i) (m i)) →
    ∃ n : MarkMap T (UPP.upSheet U (fun _ => C)), DiagTransfer U l r W m n

end Conjectures.Bsd.LowerWaveEV1
