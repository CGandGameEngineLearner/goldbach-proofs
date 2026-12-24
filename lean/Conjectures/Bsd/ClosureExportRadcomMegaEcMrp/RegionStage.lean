import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp.RegionCore

/-!
Conditional stage interfaces decomposing Region/{FramesProof,CapacityProof,
InverseProof,SplitProof,RayProof,Proof,Tangent}.lean over QMat.RankTheory
and HMat.HMatTheory.
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp.HMat.Region

open Filter Topology

/-- Frame and separator construction laws (Region/FramesProof.lean). -/
class FrameLaws : Prop where
  exists_frame {α : Type} {I : HMat α} (hi : 0 ≤ I) {β : Type} [Finite β]
      (card : Nat.card β = I.mat.rank) :
      ∃ X : QMat α β, I.IsFrame X ∧ X.ColLE I.mat
  exists_frame_in {α : Type} {I : HMat α} (hi : 0 ≤ I) {K : QField} (hiK : I.EntriesIn K)
      {β : Type} [Finite β] (card : Nat.card β = I.mat.rank) :
      ∃ X : QMat α β, I.IsFrame X ∧ X.ColLE I.mat ∧ X.EntriesIn K
  exists_tframe_in {α : Type} {I C : HMat α} (h : I.IsCost C)
      {K : QField} (hiK : I.EntriesIn K) (hcK : C.EntriesIn K)
      {β : Type} [Finite β] (card : Nat.card β = I.mat.rank - C.mat.rank) :
      ∃ Y : QMat α β, I.IsTFrame C Y ∧ Y.ColLE I.mat ∧ Y.EntriesIn K
  exists_separator_in {α : Type} {I J : HMat α} (hi : 0 ≤ I) (hj : 0 ≤ J)
      (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      {K : QField} (hiK : I.EntriesIn K) (hjK : J.EntriesIn K) :
      ∃ M : QMat α α, I.mat * M = I.mat ∧ J.mat * M = 0 ∧
        M.ColLE (I + J).mat ∧ M.EntriesIn K

/-- Tangent inverse and resolvent laws (Region/InverseProof.lean, Region/Tangent.lean). -/
class InverseLaws : Prop where
  tinv_tframe {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {β : Type} [Finite β] {Y : QMat α β} (hy : I.IsTFrame C Y) (hs : Y.ColLE I.mat) :
      I.tinv C W = (W.pull Y).inv.push Y
  tinv_resolvent {α : Type} {I C W Z : HMat α} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) (hq : 0 < I.capacity C Z) :
      (I.tinv C W).mat - (I.tinv C Z).mat =
        (I.tinv C W).mat * (Z.mat - W.mat) * (I.tinv C Z).mat
  tinv_antitone {α : Type} {I C W Z : HMat α} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) (hle : C.TLe W Z) :
      I.tinv C Z ≤ I.tinv C W

/-- Disjoint splitting and Schur complement laws (Region/SplitProof.lean). -/
class SplitLaws : Prop where
  capacity_sum {α : Type} {I J C D W Z : HMat α} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat) :
      (I + J).capacity (C + D) (W + Z) = I.capacity C W * J.capacity D Z
  capacity_schur {α : Type} {I J C D W Z : HMat α} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
      {B : QMat α α} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat) :
      (I + J).capacity (C + D) (W + Z + (2 : ℝ) • B.herm) =
        I.capacity C W * J.capacity D (Z - (I.tinv C W).pull B)

/-- Rank-one ray and slope laws (Region/RayProof.lean). -/
class RayLaws : Prop where
  capacity_slope {α : Type} {I C W : HMat α} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {v : QRow α} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) :
      I.capacity (C + v.sq) W = I.capacity C W * (I.tinv C W).quad v.adj
  capacity_ray {α : Type} {I C : HMat α} (h : I.IsCost C)
      (W : HMat α) {v : QRow α} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) :
      ∃ a : ℝ, ∀ t : ℝ, I.capacity C (W + t • v.sq) =
        I.capacity (C + v.sq) W * max (a + t) 0

/-- Full assembled Region analysis stage (Region/Proof.lean). -/
class AnalysisStage : Prop where
  theory : RegionTheory
  frames : FrameLaws
  inverses : InverseLaws
  splits : SplitLaws
  rays : RayLaws

end Conjectures.Bsd.MegaEcMrp.HMat.Region
