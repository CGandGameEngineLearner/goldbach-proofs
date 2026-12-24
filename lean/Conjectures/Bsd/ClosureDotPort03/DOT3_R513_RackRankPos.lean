import Conjectures.Bsd.ClosureDotPort03.DOT3_R506_RackMeasured
import Conjectures.Bsd.ClosureDotPort03.DOT3_R507_RackPullLength
import Conjectures.Bsd.ClosureP15RBalancedSub
/-! Actual object rank positivity for supplied RRack from all-vertex faithfulness, genuine zero multiplier and BSub.full_zero. Original Cat/Length/Build 44932fce93575dd5d4ae27efc12973dfe2faafbb and Pack 5416238561110a63c1628cfcdbb28a846c50250e. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open ClosureP15RKernelBalancedAux

private theorem rackZeroRankFullBotR513 {W : Coh} [W.Here] {P : GoodSet}
    (r : W.RRack P) [r.cat.Length]
    (ht : ∀ Y : r.cat.Ob, W.r ((r.pt (.tape 1)).ob Y) = Y.rk)
    (X : r.cat.Ob) (hz : X.rk = 0) : X.full = ⊥ := by
  have hρ : (r.table X).ρ = 0 := (rackRhoFromTapeR506 r ht X).trans hz
  have hF := (r.property X).toWeakRF.toSharpRF.toPeriodRF.toBaseRF
  have hfull (i : SlotV) : ((r.pt i).ob X).full = ⊥ := by
    change ((r.table X).obj i).full = ⊥
    apply BSub.full_zero (hF.bundle i)
    rw [hF.rank,hρ,zero_mul]
  have he : ∀ i, (r.pt i).arr X.id = (r.pt i).arr (X.zero X) := by
    intro i
    have hs : ((r.pt i).arr X.id).src = ((r.pt i).arr (X.zero X)).src := by
      rw [(r.pt i).src_arr,(r.pt i).src_arr] <;> rfl
    have htgt : ((r.pt i).arr X.id).tgt = ((r.pt i).arr (X.zero X)).tgt := by
      rw [(r.pt i).tgt_arr,(r.pt i).tgt_arr] <;> rfl
    refine Arr.ext hs htgt fun x => ?_
    have hx := ((r.pt i).arr X.id).apply_mem x
    have hy := ((r.pt i).arr (X.zero X)).apply_mem x
    rw [(r.pt i).tgt_arr] at hx hy
    change ((r.pt i).arr X.id).run x ∈ ((r.pt i).ob X).full at hx
    change ((r.pt i).arr (X.zero X)).run x ∈ ((r.pt i).ob X).full at hy
    rw [hfull i] at hx hy
    exact ((memBot _).mp hx).trans ((memBot _).mp hy).symm
  have hid : X.id = X.zero X := r.faithful ⟨rfl,rfl⟩ he
  apply bot_unique
  intro x hx
  have h := congrArg (fun f : r.cat.Arr => f.run x) hid
  change r.cat.pr X x = 0 at h
  exact (memBot x).mpr ((r.cat.pr_self X hx).symm.trans h)

theorem rackPullObjectPosR513 {W : Coh} [W.Here] {P : GoodSet}
    (r : W.RRack P) :
    letI := rackPullLengthActualR507 r
    ∀ X : r.cat.Ob, X.full ≠ ⊥ → 0 < X.rk := by
  letI : r.cat.Length := rackPullLengthActualR507 r
  have ht : ∀ Y : r.cat.Ob, W.r ((r.pt (.tape 1)).ob Y) = Y.rk :=
    rackPullRankActualR507 r
  intro X hx
  have hn : 0 ≤ X.rk := Cut.len_nonneg _
  exact lt_of_le_of_ne hn (fun h => hx (rackZeroRankFullBotR513 r ht X h.symm))
end Dot3Private
