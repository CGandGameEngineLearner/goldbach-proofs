import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06

/-!
Pure signature-only interfaces for WeakBSD Lower Wave E Part 2:
- Task 5: `TransferPipelineTheory` (`C06/Transfer/{Service,Cast,Supply,Unfreeze}`)
- Task 6: `PairedSeedTheory` (`C06/Paired/{Last,Play,Theory,Proof}`)
- Task 7: `OrientationAlignTheory` (`C06/Orientation/{Theory,AlignProof}`)
- Task 8: `OrientationSynthesisPDClosureTheory` (`C06/Orientation/{PDClosure,Theory}`)

Reuses `SeedC03`, `SeedC04`, `C06StageSig`, `TowerUnified`, `RadcomC06Faithful`, and
`RadcomMegaC04C06` verbatim with zero duplicate declarations and zero proof bodies.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.LowerWaveEV1

open Filter Topology
open scoped Quaternion BigOperators
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.C06StageSig
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC04C06 (neutralSheet PacketRFFull PacketRFMarked
  TestsGood TestsTagged Wide Coords)
open Conjectures.Bsd.TowerUnified (HMatEquiv ColorEquiv)

/-! ## Task 5: Transfer Pipeline & Unfreeze Tower (`C06/Transfer/{Service,Unfreeze}`) -/

/-- Diagonal Hermitian matrix predicate (`HMat.Diagonal`). -/
def hmatDiag {ι : Type} (A : SeedC03.HMat ι) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → A i j = 0

/-- Packet-shift compatibility step data for `C06/Transfer/Unfreeze`. -/
structure TransferStepData (s : ℕ → Finset ℕ) (B : ℕ → SeedC03.HMat ℕ)
    (N : Sheet) [N.Length] (Y : ℕ → N.Ob) : Prop where
  mono (n : ℕ) : s n ⊆ s (n + 1)
  valid (n : ℕ) : (WallDom.rat (s (n + 1) \ s n)).Valid (B n)
  posDef (n : ℕ) : (B n).PosDefOn (s (n + 1) \ s n)
  diag (n : ℕ) : hmatDiag (B n)
  norm (n : ℕ) : ((B n).restr (s (n + 1) \ s n)).detP * (Y n).rk = 1

/-- Marked packet transfer service (`C06/Transfer/Service`). -/
class TransferLiftService : Prop where
  lift (T : SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Monster W]
    {P : GoodSet} [RRegular W P] [(R W P).Linear KB]
    [Wide W.Neutral] [(neutralSheet W).Length]
    {E : SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ} {q : PacketRF W P E} :
    (∀ p : Nat.Primes, p ∈ P → CurveGood E p) →
    Sep.CatSep D₀ (neutralSheet W) →
    (∀ s : Finset ℕ,
      let w := q.shift (-SeedC03.HMat.diagId s)
      PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) →
    ∀ (c : SeedC03.Color) (s : Finset ℕ), (∀ i ∈ s, SeedC03.color i = c) →
      ∃ (q' : PacketRF W P E) (m : TowerUnified.MarkMap T (R W P)),
        PacketRFFull q' s 1 K ∧ PacketRFMarked q' s m

/-- Unfreezing tower of marked packets across an increasing axis sequence (`C06/Transfer/Unfreeze`). -/
class TransferUnfreezeTheory : Prop where
  tower (T : SeedEcTower.Tower) [T.Laws]
    {W : Coh} [Coords W] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [Monster W]
    {P : GoodSet} [RRegular W P] [(R W P).Linear KB]
    [Wide W.Neutral] [(neutralSheet W).Length]
    {E : SeedEcTower.Curve} {K : ℝ}
    {s : ℕ → Finset ℕ} (B : ℕ → SeedC03.HMat ℕ) (Y : ℕ → (neutralSheet W).Ob) :
    (∀ p : Nat.Primes, p ∈ P → CurveGood E p) →
    TransferStepData s B (neutralSheet W) Y →
    (∀ n, ∃ (q : PacketRF W P E) (m : TowerUnified.MarkMap T (R W P)),
      PacketRFFull q (s n) 1 K ∧ PacketRFMarked q (s n) m) →
    ∃ (q : ℕ → PacketRF W P E) (m : ℕ → TowerUnified.MarkMap T (R W P)),
      ∀ n, PacketRFFull (q n) (s n) 1 K ∧ PacketRFMarked (q n) (s n) (m n)

/-- Combined Wave-E transfer pipeline contract. -/
def TransferPipelineTheory : Prop :=
  TransferLiftService ∧ TransferUnfreezeTheory

/-! ## Task 6: Paired Seed Construction (`C06/Paired/{Last,Play,Theory,Proof}`) -/

/-- Paired scale parameter `n + 1` (`C06/Paired/Last`). -/
def pairedMeter (n : ℕ) : ℚ := (n : ℚ) + 1

/-- Zoom factor `m + m⁻¹` (`C06/Paired/Last`). -/
def pairedZoom (n : ℕ) : ℚ := pairedMeter n + (pairedMeter n)⁻¹

/-- Stretch factor `(m + m⁻¹)^2` (`C06/Paired/Last`). -/
def pairedStretch (n : ℕ) : ℚ := pairedZoom n ^ 2

/-- Gap threshold constant `10^(-14)` (`C06/Paired/Last`). -/
def pairedLevel : ℝ := ((10 : ℝ) ^ 14)⁻¹

/-- Ordered pair of distinct axes used in paired seed construction (`C06/Frame/Raw`). -/
structure PairedPos where
  a : ℕ
  b : ℕ
  ne : a ≠ b
  color_b : SeedC03.color b = .M

/-- Union of horizontal and vertical axes in a finite family of positions. -/
def pairedMarks (p : Finset PairedPos) : Finset ℕ :=
  p.image PairedPos.a ∪ p.image PairedPos.b

/-- High positive-definite domain `{A | (A - 100 I).PosDefOn (marks p)}` (`C06/Paired/Last`). -/
def pairedHigh (p : Finset PairedPos) : Set (SeedC03.HMat ℕ) :=
  {A | (A - (100 : ℝ) • SeedC03.HMat.diagId (pairedMarks p)).PosDefOn (pairedMarks p)}

/-- Diagonal product weight on a finite family of positions (`C06/Paired/Last`). -/
def pairedWeight (p : Finset PairedPos) (A : SeedC03.HMat ℕ) : ℝ :=
  ∏ x ∈ p, (A.diagonal x.b + A.diagonal x.a)

/-- High-domain pencil contract with exact diagonal weight (`C06/Paired/Last.High`). -/
structure PairedHigh {T : SeedEcTower.Tower} {C : Sheet} [C.Linear KB] [C.Length]
    (F : TowerUnified.Pen T C) (p : Finset PairedPos) : Prop where
  supp : F.supp = pairedMarks p
  dom : F.dom = (HMatEquiv ℕ) '' pairedHigh p
  diag {A : SeedC03.HMat ℕ} :
    A ∈ pairedHigh p → hmatDiag A →
    (F.obj (HMatEquiv ℕ A)).rk = pairedWeight p A

/-- Paired raw seed bundle over a coherent neutral sheet (`C06/Paired/Theory`). -/
def PairedRawSeed (T : SeedEcTower.Tower) (C : Sheet) [C.Linear KB] [C.Length] : Prop :=
  (∃ delta : ℝ, 0 < delta) ∧
  (∀ c : SeedC03.Color,
    ∃ (e f : Face),
      e.shape = ⟨ColorEquiv c, .M⟩ ∧ f.shape = ⟨ColorEquiv c, .M⟩ ∧ Disjoint e.supp f.supp) ∧
  (∀ p : Finset PairedPos,
    p.Nonempty → ∃ F : TowerUnified.Pen T C, PairedHigh F p)

/-- Paired-module seed theorem (`C06/Paired/Theory` + `C06/Paired/Proof`). -/
class PairedSeedTheory : Prop where
  seed (T : SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge]
    (W : Coh) (P : GoodSet)
    [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
    [RRegular W P] [(R W P).Linear KB] [Wide W.Neutral]
    [(neutralSheet W).Length] [(neutralSheet W).Linear KB]
    (good : ∀ c : SeedC03.Color, ∀ p ∈ P, CurveGood (colorCurve c T.E) p)
    (marker : ∀ (c : SeedC03.Color) (ys : Finset ℕ), 2 ≤ ys.card →
      (∀ i ∈ ys, SeedC03.color i = .M) →
      ∃ (K : ℝ) (q : PacketRF W P (colorCurve c T.E))
        (m : TowerUnified.MarkMap T (R W P)),
        0 ≤ K ∧ PacketRFFull q ys 1 K ∧ PacketRFMarked q ys m) :
    PairedRawSeed T (neutralSheet W)

/-! ## Task 7: Orientation Alignment (`C06/Orientation/{Theory,AlignProof}`) -/

/-- Single-edge normalized positive-definite pen (`C06/Orientation/Theory.Single`). -/
structure OriSingle {T : SeedEcTower.Tower} {C : Sheet} [C.Linear KB] [C.Length]
    (e : Face) (F : TowerUnified.Pen T C) : Prop where
  supp : F.supp = e.supp
  pd_mem {A : SeedC03.HMat ℕ} : A.PosDefOn e.supp → HMatEquiv ℕ A ∈ F.dom
  diag {x y : ℚ} : 0 < x → 0 < y →
    (F.obj (HMatEquiv ℕ (e.diag (x : ℝ) (y : ℝ)))).rk = (x : ℝ) + (y : ℝ)

/-- External square gap test at basepoint half-identity (`C06/Orientation/Theory.gap`). -/
def oriGap {T : SeedEcTower.Tower} {C : Sheet} [C.Linear KB] [C.Length]
    (e f : Face) (F : TowerUnified.Pen T C) (q : ℍ) : ℝ :=
  sfGap (fun A => (F.obj (HMatEquiv ℕ (A + (1 / 2 : ℝ) • SeedC03.HMat.diagId (e.supp ∪ f.supp)))).rk)
    e.b f.b e.a f.a q

/-- Bijection placing face `e` onto face `f` (`C06/Orientation/Face`). -/
def oriPlacePerm (e f : Face) (i : ℕ) : ℕ :=
  if i = e.a then f.a else if i = e.b then f.b else i

/-- Aligned anchor criterion (`C06/Orientation/Theory.Anchors`). -/
def OriAnchors (T : SeedEcTower.Tower) (C : Sheet) [C.Linear KB] [C.Length] [C.Tensor] : Prop :=
  ∀ c : SeedC03.Color, ∃ (e f : Face) (F G : TowerUnified.Pen T C),
    e.shape = ⟨ColorEquiv c, .M⟩ ∧ f.shape = ⟨ColorEquiv c, .M⟩ ∧ Disjoint e.supp f.supp ∧
    OriSingle e F ∧
    (∀ W : SeedC03.HMat ℕ, G.obj (HMatEquiv ℕ W) = F.obj (HMatEquiv ℕ W)) ∧
    oriGap e f G 1 = 0 ∧
    (c = .M → 0 < oriGap e f G ⟨0, 1, 0, 0⟩)

/-- Orientation alignment theorem (`C06/Orientation/Theory.AlignTheory`). -/
class OrientationAlignTheory : Prop where
  anchors [UPTheory] (T : SeedEcTower.Tower) [T.Laws] (C : Sheet)
    [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Tag]
    [C.Length] [C.ProductLength] [C.Complete] [FullScale C] :
    PairedRawSeed T C → OriAnchors T C

/-! ## Task 8: PD Closure & Orientation Synthesis (`C06/Orientation/{PDClosure,Theory}`) -/

/-- Limit realization for sequences of positive-definite pens (`C06/Orientation/PDClosure`). -/
class OriPDClosureTheory : Prop where
  realize [UPTheory] {T : SeedEcTower.Tower} [T.Laws] {C : Sheet}
    [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Biexact]
    [C.Length] [C.ProductLength]
    {s t : Finset ℕ} {F : ℕ → TowerUnified.Pen T C} {G : TowerUnified.Pen T C}
    (hs : ∀ i, (F i).supp = s) (ht : G.supp = t) (hd : Disjoint s t)
    (p q : SeedC03.HMat ℕ → ℝ)
    (hp : ∀ W : SeedC03.HMat ℕ, W.On s →
      Tendsto (fun i => ((F i).obj (HMatEquiv ℕ W)).rk) atTop (nhds (p W)))
    (hq : ∀ W : SeedC03.HMat ℕ, W.On (s ∪ t) →
      Tendsto (fun i => (((F i).obj (HMatEquiv ℕ W)) * (G.obj (HMatEquiv ℕ W))).rk)
        atTop (nhds (q W))) :
    ∃ A : TowerUnified.Pen T C, A.supp = s ∧
      (∀ W : SeedC03.HMat ℕ, W.On s → (A.obj (HMatEquiv ℕ W)).rk = p W) ∧
      (∀ W : SeedC03.HMat ℕ, W.On (s ∪ t) →
        ((A.obj (HMatEquiv ℕ W)) * (G.obj (HMatEquiv ℕ W))).rk = q W)

/-- Synthesis of good tagged quaternionic tests from aligned anchors (`C06/Orientation/Theory.SynthesisTheory`). -/
class OrientationSynthesisTheory : Prop where
  tests [UPTheory] (T : SeedEcTower.Tower) [T.Laws] (C : Sheet)
    [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Tag]
    [C.Length] [C.ProductLength] [C.Complete] [FullScale C] :
    OriAnchors T C → ∃ Y : TowerUnified.Tests T C, TestsGood Y ∧ TestsTagged Y

/-- Combined orientation class matching `C06/Orientation/Theory.Orientation`. -/
class OrientationTheory : Prop where
  tests [UPTheory] (T : SeedEcTower.Tower) [T.Laws] (C : Sheet)
    [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Biexact] [C.Tag]
    [C.Length] [C.ProductLength] [C.Complete] [FullScale C] :
    PairedRawSeed T C → ∃ Y : TowerUnified.Tests T C, TestsGood Y ∧ TestsTagged Y

/-- Zero-gap glue mirroring `C06/Orientation/Theory.orientation`. -/
def GlueOrientationFromAlignAndSynthesis : Prop :=
  ∀ [OrientationAlignTheory] [OrientationSynthesisTheory], OrientationTheory

end Conjectures.Bsd.LowerWaveEV1
