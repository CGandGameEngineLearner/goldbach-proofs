import Mathlib
import Conjectures.Bsd.ClosureBridgeLowerMega
import Conjectures.Bsd.ClosureLowShortBridge
import Conjectures.Bsd.PortC15TrackIndependent
import Conjectures.Bsd.ClosureLowShortBridge

open Conjectures.Bsd
open Conjectures.Bsd.BridgeLowerMega

namespace ShortLowerBridge

theorem extractPoints (data : PortShortTrackData) : SpineLowerShort := by
  intro a b h k hk ord
  obtain ⟨R, c, pos, large, P, C, B, bound⟩ := data a b h k hk ord
  exact ⟨P, PortC15TrackIndependent _ k hk R c pos large P C B bound⟩

/-- Work at the actual analytic order. No uniqueness of the L-function or
arithmetic upper bound is needed for this implication. -/
theorem rankAtOrder (short : SpineLowerShort)
    (E : WeierstrassCurve ℚ) [hE : E.IsElliptic] (L : ℂ → ℂ)
    (hL : IsLFunction E L) (k : ℕ) (ord : analyticOrderAt L 1 = (k : ℕ∞)) :
    (k : Cardinal) ≤ pointRank E.toAffine := by
  by_cases zero : k = 0
  · simp [zero]
  obtain ⟨a, b, good, c, hc⟩ := ClosureLowShortBridge.1 E hE
  have tuple := short a b good k (Nat.pos_of_ne_zero zero) ⟨E, hE, c, hc, L, hL, ord⟩
  change c • E = weier a b at hc
  rw [← hc] at tuple
  obtain ⟨P, free⟩ := tuple
  have hp : LinearIndependent ℤ P := Fintype.linearIndependent_iff.mpr
    fun v hv i => congrFun (free v hv) i
  have mono := LinearMap.rank_le_of_injective
    (ChangePoints.hom E c).toIntLinearMap (ChangePoints.inj E c)
  exact le_trans (by simpa using hp.cardinal_le_rank) mono

theorem lower (upper : RankUpperRational) (short : SpineLowerShort) :
    RankLowerRational := by
  intro E _ L hL m hm
  obtain ⟨k, ord, _⟩ := (upper E L hL).2
  rw [ord, ENat.natCast_le_natCast] at hm
  exact le_trans (Nat.cast_le.mpr hm) (rankAtOrder short E L hL k ord)

end ShortLowerBridge

theorem Conjectures.Bsd.BridgeLowerTrackToLowerRational : (Conjectures.Bsd.BridgeLowerMega.RankUpperRational → Conjectures.Bsd.BridgeLowerMega.PortShortTrackData → Conjectures.Bsd.BridgeLowerMega.SpineLowerShort ∧ Conjectures.Bsd.BridgeLowerMega.RankLowerRational) := by
  intro upper data
  have short := ShortLowerBridge.extractPoints data
  exact ⟨short, ShortLowerBridge.lower upper short⟩
