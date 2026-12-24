import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.Slots
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.STServices
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.EPolyTests
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06.FanPacket

/-!
Faithful plain-term signature export for `C04.Join.Construction` and `C06.Stage`
(using `SeedC04.Sep.CatSep` on the neutral sheet `neutralSheet W`, `RadcomC06Faithful.Monster`,
`RadcomC06Faithful.RRegular`, `RadcomC06Faithful.PacketRF`, and `TowerUnified.{Tests, MarkMap}`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
C04/Join/Construction.lean and C06/Stage.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC04C06

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful Conjectures.Bsd.TowerUnified

/-- Simultaneous construction of saturated coherent worlds with full triangle packets
(`C04/Join/Construction.lean:10`). -/
class Construction : Prop where
  simultaneous (s : Finset SeedEcTower.Curve) (ne : s.Nonempty) :
    ∃ (P : GoodSet) (W : Coh)
      (_ : Coords W) (_ : W.Dense) (_ : W.Trimmed)
      (_ : W.TorComplete) (_ : W.Scaled) (_ : Monster W)
      (_ : RRegular W P) (_ : Wide W.Neutral)
      (_ : (neutralSheet W).Length) (_ : (neutralSheet W).Tensor)
      (_ : (neutralSheet W).Linear KB) (_ : (neutralSheet W).Tag),
      W.Bookable ∧ (∃ D₀, Sep.CatSep D₀ (neutralSheet W)) ∧
      ∀ E ∈ s, (∀ p ∈ P, CurveGood E p) ∧
        ∃ (K : ℝ) (q : PacketRF W P E), 0 ≤ K ∧
          ∀ a : Finset ℕ,
            PacketRFFull (q.shift (-SeedC03.HMat.diagId a)) a 1 K ∧
            (q.shift (-SeedC03.HMat.diagId a)).toWallRep.Triangle a

/-- Stage `C06`: construction of tagged good quaternionic tests and marked full packets
(`C06/Stage.lean:11`). -/
class C06Stage : Prop where
  build (T : SeedEcTower.Tower) [T.Laws] [T.Levels] [T.Bridge]
    (W : Coh) (P : GoodSet)
    [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
    [RRegular W P] [(R W P).Linear KB] [Wide W.Neutral]
    [(neutralSheet W).Length] [(neutralSheet W).Tensor]
    [(neutralSheet W).Linear KB] [(neutralSheet W).Tag]
    (sep : ∃ D₀, Sep.CatSep D₀ (neutralSheet W))
    (input : ∀ h : Color, (∀ p ∈ P, CurveGood (colorCurve h T.E) p) ∧
      ∃ (K : ℝ) (q : PacketRF W P (colorCurve h T.E)), 0 ≤ K ∧
        ∀ a : Finset ℕ,
          PacketRFFull (q.shift (-SeedC03.HMat.diagId a)) a 1 K ∧
          (q.shift (-SeedC03.HMat.diagId a)).toWallRep.Triangle a) :
    (∃ Y : Tests T (neutralSheet W), TestsGood Y ∧ TestsTagged Y) ∧
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ s : Finset ℕ, s.Nonempty → (∀ i ∈ s, color i = .E) →
        ∃ (q : PacketRF W P T.E) (m : MarkMap T (R W P)),
          PacketRFFull q s 1 K ∧ PacketRFMarked q s m

end Conjectures.Bsd.RadcomMegaC04C06
