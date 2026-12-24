import Conjectures.Bsd.ClosureDotPort03.DOT3_R507_RackPullLength
import Conjectures.Bsd.ClosureDotPort03.DOT3_R506_RackMeasured
import Conjectures.Bsd.ClosureDotPort03.DOT3_R513_RackRankPos
/-! Actual global pull-length Ranked from true rack object positivity and finite cover. No RPack premise. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open ClosureP15RKernelBalancedAux

private theorem fiberStrictFromObjectPosR513 {C : Sheet} [C.Ab] [C.Length]
    (hp : ∀ X : C.Ob, X.full ≠ ⊥ → 0 < X.rk)
    (X : C.Ob) (U V : C.Cut) (huv : U < V) (hv : V ≤ X.full) :
    len U < len V := by
  let q := X.proj U
  have hU : U ≤ X.full := huv.le.trans hv
  have hvq : V ≤ q.src.full := by rw [show q.src = X from Ob.src_proj ..]; exact hv
  have hk : q.ker = U := Ob.ker_proj hU
  have hn : q.map V ≠ ⊥ := by
    intro h
    have hl := (Arr.map_eq_bot_iff hvq).mp h
    rw [hk] at hl
    exact huv.not_ge hl
  have hm : q.map V ≤ q.tgt.full := mapLeFull q V
  have hfull : (q.tgt.sub (q.map V)).full ≠ ⊥ := by
    intro hz
    let j := q.tgt.incl (q.map V)
    have hj : j.im = q.map V := Ob.im_incl hm
    have hsrc : j.src = q.tgt.sub (q.map V) := Ob.src_incl ..
    have hmapbot : j.map ⊥ = ⊥ := by
      apply Cut.sg_injective
      change AddSubgroup.map j.run (⊥ : AddSubgroup C.El) = ⊥
      exact AddSubgroup.map_bot _
    rw [Arr.im,hsrc,hz,hmapbot] at hj
    exact hn hj.symm
  have hpos : 0 < len (q.map V) := by
    rw [← rankOfSubCutR506 hm]
    exact hp _ hfull
  have e := (Length.charge C).map q hvq
  change len (q.map V) + len (V ⊓ q.ker) = len V at e
  rw [hk,inf_eq_right.mpr huv.le] at e
  linarith

theorem rackPullRankedR513 {W : Coh} [W.Here] {P : GoodSet}
    (r : W.RRack P) :
    letI := rackPullLengthActualR507 r
    r.cat.Ranked := by
  letI : W.C.Length := pullLengthActualR507 W.η
  letI : r.cat.Length := pullLengthActualR507 (r.pt (.tape 1))
  have hp : ∀ X : r.cat.Ob, X.full ≠ ⊥ → 0 < X.rk := rackPullObjectPosR513 r
  exact rankedPullFromFiberStrictR513 (r.pt (.tape 1))
    (fiberStrictFromObjectPosR513 hp)
end Dot3Private
