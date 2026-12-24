import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC09C10
import Conjectures.Bsd.ClosureExportRadcomMegaC11C13
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureExportRadcomC08Spine

/-!
Parameterized interface for the unmerged `C07`/`C08`/`SplitSpine`/`PadTheory` module
(`ClosureExportRadcomMegaC07C08` is not yet on `origin/main`).
All types reference only merged `origin/main` modules.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C07/D/Stage.lean, C08/Core/Pads.lean, C08/Split/Spine.lean.
-/

noncomputable section

namespace Conjectures.Bsd.BridgeLowerMega

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet EvalTheory)
open Conjectures.Bsd.SeedC07 (QGroup Rotation PhaseRF)
open Conjectures.Bsd.SeedC08 (PadSupply)
open Conjectures.Bsd.RadcomC06Faithful (RRegular PacketRF CurveGood colorCurve R)
open Conjectures.Bsd.RadcomMegaC04C06
  (Coords Wide neutralSheet TestsGood TestsTagged PacketRFFull PacketRFMarked)
open Conjectures.Bsd.RadcomC08Spine (Rotor HasTapes Optimal)
open Conjectures.Bsd.TowerUnified (Tests MarkMap)

/-- Mirror of `C07.Input` over merged `RadcomMegaC04C06` and `RadcomC06Faithful` types. -/
structure C07InputBridge {T : SeedEcTower.Tower} {W : Coh} [Coords W]
    [Wide W.Neutral] [(neutralSheet W).Length] [(neutralSheet W).Tensor]
    [(neutralSheet W).Linear KB] [(neutralSheet W).Tag]
    (P : GoodSet) [RRegular W P] [(R W P).Linear KB]
    (Y : Tests T (neutralSheet W)) (K : ℝ) : Prop where
  primes : ∀ h : Color, ∀ p ∈ P, CurveGood (colorCurve h T.E) p
  good : TestsGood Y
  tagged : TestsTagged Y
  nonneg : 0 ≤ K
  supply (s : Finset ℕ) : s.Nonempty → (∀ i ∈ s, Conjectures.Bsd.SeedC03.color i = Color.E) →
    ∃ (q : PacketRF W P T.E) (m : MarkMap T (R W P)),
      PacketRFFull q s 1 K ∧ PacketRFMarked q s m

/-- Output bundle of `C07.Stage.build` matching `C07/D/Stage.lean` (`G, R, F, laws`). -/
structure C07Built [EvalTheory] (W : Coh) [W.Here] (P : GoodSet) (E : SeedEcTower.Curve) : Prop where
  exists_data :
    ∃ (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G),
      G.Full ∧ R.Haar ∧ R.Trace (fun p =>
        letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
        (p.val : ℤ) + 1 - (Nat.card (E.Point (ZMod p.val)) : ℤ)) ∧
      F.Ready R ∧ F.fam.ρ = 1

/-- Parameterized `C07.Stage` obligation (standing in for unmerged `ClosureExportRadcomMegaC07C08`). -/
class C07StageSupply [EvalTheory] : Prop where
  build {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Dense] [W.Trimmed] [RadcomC06Faithful.Monster W]
    [W.TorComplete] [W.Scaled]
    {P : GoodSet} [RRegular W P] [(R W P).Linear KB]
    [Wide W.Neutral] [(neutralSheet W).Length] [(neutralSheet W).Tensor]
    [(neutralSheet W).Linear KB] [(neutralSheet W).Tag]
    {Y : Tests T (neutralSheet W)} {K : ℝ} :
    C07InputBridge P Y K → C07Built W P T.E
  push {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W V : Coh} [Coords W] [Coords V] [W.Scaled] [V.Scaled] [W.TorComplete] [V.TorComplete]
    {P : GoodSet} [RRegular W P] [RRegular V P]
    {G : QGroup} {R : Rotation (W.evalBase P) G} (f : W.Strong V) [f.toMap.Here] :
    (∀ p ∈ P, CurveGood T.E p) → R.Haar →
    ∃ S : Rotation (V.evalBase P) G, S.Haar ∧
      ∀ p ω, S.h p ω = R.h p (f.toMap.eval (some p.val) ω)

/-- Parameterized `C08.PadTheory` obligation (`C08/Core/Pads.lean`, unmerged in `C07C08`). -/
class PadTheorySupply : Prop where
  padSupply {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G)
    [R.Law] [HasTapes R] [Optimal R.action] :
    PadSupply R.action

/-- Parameterized `C08.Split.Spine` obligation (`C08/Split/Spine.lean`, unmerged in `C07C08`). -/
class SplitSpineSupply [UPTheory] : Prop where
  splitting (W : Coh) [W.Here] [W.Linear KB] [W.Dense] [W.Trimmed] [W.Scaled]
    [RadcomC06Faithful.Monster W]
    [Wide W.Neutral] [(neutralSheet W).Ab] [(neutralSheet W).Length] [(neutralSheet W).Tensor]
    [(neutralSheet W).Rectangle] [(neutralSheet W).Ranked] [(neutralSheet W).ProductLength]
    [(neutralSheet W).Linear KB] [(neutralSheet W).Tag]
    {ι : Type 1} (U : Ultrafilter ι) [RadcomC09C10.FreeUl U]
    (up : RadcomC09C10.UPBundle U (fun _ => neutralSheet W)) :
    @RadcomMegaC11C13.RepSplitting up.D up.length up.ranked up.tensor

/-- Combined unmerged `C07`/`C08` obligations required along `Spine.lowerShort`. -/
structure C07C08LowerSupply [UPTheory] [EvalTheory] : Prop where
  c07 : C07StageSupply
  pad : PadTheorySupply
  split : SplitSpineSupply

/-- Parameterized `C08Spine` merged bundle (`ClosureExportRadcomC08Spine`). -/
structure C08SpineBundle [EvalTheory] : Prop where
  optimizer : RadcomC08Spine.OptimizerTheory
  persistence : RadcomC08Spine.Persistence
  phasePrice : RadcomC08Spine.PhasePriceTheory

end Conjectures.Bsd.BridgeLowerMega
