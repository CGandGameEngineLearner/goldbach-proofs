import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

/-!
Signature-only interfaces for the `C08.SplitSpine` and `C06.Stage` waves of WeakBSD Lower
(`L-bsd-rank-lower-rational`). Directly targets the merged canonical classes
`RadcomMegaC07C08.SplitSpine` and `RadcomMegaC04C06.C06Stage` with zero adapter gap.

Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- `OAI/NumberTheory/BSD/RADCOM/Cat/{FullScale,Saturation/Defs}.lean`
- `OAI/NumberTheory/BSD/RADCOM/Hub/Sat/NTheory.lean`
- `OAI/NumberTheory/BSD/RADCOM/C06/Split/{Defs,Theory}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C08/Split/{Theory,SpineBuild}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C07/B/VMark/Seed.lean`
- `OAI/NumberTheory/BSD/RADCOM/C06/{Transfer/Service,Paired/Theory,Orientation/Face,Orientation/Theory,StageProof}.lean`
-/

noncomputable section

namespace Conjectures.Bsd.LowerSweetSpotV1

open Filter
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC04C06 (neutralSheet PacketRFFull PacketRFMarked
  TestsGood TestsTagged C06Stage)
open Conjectures.Bsd.RadcomMegaC07C08

/-! ## 1. `C08.Split` and shared `NSatTheory` / `SplittingTheory` interfaces -/

/-- Supply of objects for normalization at arbitrary nonnegative real ranks
(`Cat/FullScale.lean`). -/
class SheetFullScale (C : Sheet) [C.Length] : Prop where
  has_scale (r : ℝ) : 0 ≤ r → ∃ X : C.Ob, X.rk = r

/-- Return map from a rank ultraproduct back to `C` fixing designated objects
(`Cat/Saturation/Defs.lean`). -/
structure SheetRet [UPTheory] {ι : Type} [Small.{1} ι] (C : Sheet)
    [C.Length] [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength]
    (U : Ultrafilter ι) where
  phi : (UPP.upSheet U (fun _ => C)).Map C
  total : phi.Total
  pp : phi.PP
  fixed : C.Ob → Prop
  unit_eq :
    letI : (UPP.upSheet U (fun _ => C)).Tensor := UPP.instUPTensor
    phi.ob (1 : (UPP.upSheet U (fun _ => C)).Ob) = (1 : C.Ob)

/-- Saturation on a sheet: return maps fixing any small set of arrows
(`Cat/Saturation/Defs.lean`). -/
class SheetSat [UPTheory] (C : Sheet) [C.Length] [C.Reg] [C.Tensor]
    [C.Rectangle] [C.ProductLength] : Prop where
  pin {ι : Type} (U : Ultrafilter ι) [FreeUl U] (Z : Set C.Arr) [Small.{0} Z] :
    ∃ r : SheetRet C U, ∀ f ∈ Z, r.fixed f.src ∧ r.fixed f.tgt

/-- Splitting and quantitative descent on a rank category with tensor
(`C06/Split/Defs.lean`). -/
class SheetSplitting (C : Sheet) [C.Length] [C.Ranked] [C.Tensor] [C.Rectangle] : Prop where
  splits {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G] {X : C.Ob}
    (h : 0 < X.rk) (L : Label (X * X).End G) (hL : L.IsCocycle) :
    ∃ U : Label X.End G, L.Splits U
  descent {X A : C.Ob} {u : C.Cut} (hu : u ≤ (X * A).full) :
    ∃ v : C.Cut, v ≤ X.full ∧
      dist u (v * A.full) * A.rk ≤
        dist (u * A.full) ((X.id * A.swap A).map (u * A.full))

/-- Task 6 (`C08/Split/Theory.lean`, `C06/Split/Theory.lean`, `Hub/Sat/NTheory.lean`):
Shared saturation and splitting package unlocking BOTH `SplitSpine` and `C06Stage`. -/
class SplitTheoryAndNSat [UPTheory] : Prop where
  nsat (W : Coh) [W.Core] [Monster W] [RadcomMegaC04C06.Wide W.Neutral]
    [(cohN W).Length] [(cohN W).Reg] [(cohN W).Tensor]
    [(cohN W).Rectangle] [(cohN W).ProductLength] :
    SheetSat (cohN W)
  neutral_splitting (W : Coh) [W.Here] [W.Dense] [W.Trimmed] [W.Scaled] [Monster W]
    [RadcomMegaC04C06.Wide W.Neutral]
    [(cohN W).Length] [(cohN W).Ranked] [(cohN W).Tensor] [(cohN W).Rectangle] :
    SheetSplitting (cohN W)
  ultralimit_splitting (W : Coh) [W.Here] [CohLinear W SeedC03.KB]
    [W.Dense] [W.Trimmed] [W.Scaled] [Monster W]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U] :
    @RepSplitting (UPP.upSheet U (fun _ => cohN W))
      inferInstance inferInstance UPP.instUPTensor

/-- Task 7 (`C08/Split/SpineBuild.lean`):
Zero-gap assembly of `RadcomMegaC07C08.SplitSpine` from Task 6. -/
def GlueSplitSpine : Prop :=
  ∀ [UPTheory] [SplitTheoryAndNSat.{0}], SplitSpine.{0}

/-! ## 2. `C06.Stage` interfaces (`C07/B/VMark/Seed`, `C06/Transfer/Service`, `C06/Orientation`) -/

/-- Input and output axes of an orientation face (`C06/Orientation/Face.lean`). -/
structure OriFace where
  a : ℕ
  b : ℕ
  ne : a ≠ b

/-- Color pair of a face (`C06/Orientation/Face.lean`). -/
structure OriShape where
  src : SeedC03.Color
  tgt : SeedC03.Color

def OriFace.supp (e : OriFace) : Finset ℕ := {e.a, e.b}

def OriFace.shape (e : OriFace) : OriShape :=
  ⟨SeedC03.color e.a, SeedC03.color e.b⟩

/-- Canonical seed pen predicate for paired modules (`C06/Frame/Raw.lean`). -/
structure PairedSeed (T : SeedEcTower.Tower) (C : Sheet) [C.Linear SeedC03.KB] [C.Length] : Prop where
  has_color_pair (c : SeedC03.Color) :
    ∃ (e f : OriFace), e.shape = ⟨c, .M⟩ ∧ f.shape = ⟨c, .M⟩ ∧ Disjoint e.supp f.supp

/-- Task 8 (`C07/B/VMark/Seed.lean`, `C06/Transfer/Service.lean`):
Vertical marker pencil completion and marked packet transfer service. -/
class C06VMarkSeed : Prop where
  strong {T : SeedEcTower.Tower} [T.Laws] {h : SeedEcTower.Color}
    {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]
    {q : PacketRF W P (h.curve T.E)} {s : Finset ℕ}
    {m : TowerUnified.MarkMap T (R W P)} {c K : ℝ} :
    PacketRFExt.Full q s c K → PacketRFExt.Marked q s m →
    ∃ v : VMark T h W P, v.q = q ∧ v.Valid s c K
  transfer_lift (T : SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [RadcomMegaC04C06.Coords W] [W.Scaled] [W.TorComplete]
    [W.Dense] [W.Trimmed] [Monster W]
    {P : GoodSet} [RRegular W P] [(R W P).Linear SeedC03.KB]
    [RadcomMegaC04C06.Wide W.Neutral] [(neutralSheet W).Length]
    {E : SeedEcTower.Curve} {K : ℝ} {D₀ : ℕ → ℕ}
    {q : PacketRF W P E} :
    (∀ p : Nat.Primes, p ∈ P → CurveGood E p) →
    Sep.CatSep D₀ (neutralSheet W) →
    (∀ s : Finset ℕ,
      let w := q.shift (-SeedC03.HMat.diagId s)
      PacketRFFull w s 1 K ∧ w.toWallRep.Triangle s) →
    ∀ (c : SeedC03.Color) (s : Finset ℕ), (∀ i ∈ s, SeedC03.color i = c) →
      ∃ (q' : PacketRF W P E) (m : TowerUnified.MarkMap T (R W P)),
        PacketRFFull q' s 1 K ∧ PacketRFMarked q' s m

/-- Paired seed construction and quaternionic orientation tests (`C06/Paired/Theory.lean`,
`C06/Orientation/Theory.lean`). -/
class C06PairedAndOrientation : Prop where
  seed (T : SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge]
    (W : Coh) (P : GoodSet)
    [RadcomMegaC04C06.Coords W] [W.Dense] [W.Trimmed] [Monster W]
    [W.TorComplete] [W.Scaled] [RRegular W P]
    [(R W P).Linear SeedC03.KB] [RadcomMegaC04C06.Wide W.Neutral]
    [(neutralSheet W).Length] [(neutralSheet W).Linear SeedC03.KB]
    (good : ∀ c : SeedC03.Color, ∀ p ∈ P, CurveGood (colorCurve c T.E) p)
    (marker : ∀ (c : SeedC03.Color) (ys : Finset ℕ), 2 ≤ ys.card →
      (∀ i ∈ ys, SeedC03.color i = .M) →
      ∃ (K : ℝ) (q : PacketRF W P (colorCurve c T.E))
        (m : TowerUnified.MarkMap T (R W P)),
        0 ≤ K ∧ PacketRFFull q ys 1 K ∧ PacketRFMarked q ys m) :
    PairedSeed T (neutralSheet W)
  orient [UPTheory] (T : SeedEcTower.Tower) [T.Laws] (C : Sheet)
    [C.Ab] [C.Linear SeedC03.KB] [C.Tensor] [C.Tag] [C.Length] [C.Ranked]
    [C.Rectangle] [C.Reg] [C.ProductLength] [SheetSat C] [SheetSplitting C] :
    PairedSeed T C → ∃ Y : TowerUnified.Tests T C, TestsGood Y ∧ TestsTagged Y

/-- Task 9 (`C06/StageProof.lean`):
Zero-gap assembly of `RadcomMegaC04C06.C06Stage` from Tasks 6 and 8 plus
`C06PairedAndOrientation`. -/
def GlueC06Stage : Prop :=
  ∀ [UPTheory] [SplitTheoryAndNSat.{0}] [C06VMarkSeed] [C06PairedAndOrientation],
    C06Stage

end Conjectures.Bsd.LowerSweetSpotV1
