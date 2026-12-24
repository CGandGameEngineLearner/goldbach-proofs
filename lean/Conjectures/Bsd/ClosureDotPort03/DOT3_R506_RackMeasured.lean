import Conjectures.Bsd.ClosureP15RKernelBalanced

/-! Private cut measurement from true RRack object tape rank. Actual StrictSub and PP
fields; no assumed tape cut-length or distance isometry. Original Measured/Pack.
NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Sheet.Map.Total ClosureP15RKernelBalancedAux

theorem rackRhoFromTapeR506 {W : Coh} [W.Here] {P : GoodSet}
    (r : W.RRack P) [r.cat.Length]
    (hr : ∀ X : r.cat.Ob, W.r ((r.pt (.tape 1)).ob X) = X.rk) (X : r.cat.Ob) :
    (r.table X).ρ = X.rk := by
  have h : W.r ((r.table X).T 1) = (r.table X).ρ * max (1 : ℝ) 0 :=
    (r.property X).tape.rank 1
  rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1), mul_one] at h
  change W.r ((r.pt (.tape 1)).ob X) = (r.table X).ρ at h
  exact h.symm.trans (hr X)

theorem rankOfSubCutR506 {C : Sheet} [C.Ab] [C.Length]
    {X : C.Ob} {U : C.Cut} (hu : U ≤ X.full) : (X.sub U).rk = len U := by
  have e := chargeMapMono (Length.charge C) (inclMono X U)
    (le_refl (X.incl U).src.full)
  change len (X.incl U).im = (X.sub U).rk at e
  rw [Ob.im_incl hu] at e
  exact e.symm

theorem rackCutLengthScaleR506 {W : Coh} [W.Here] {P : GoodSet}
    (r : W.RRack P) [r.cat.Length]
    (ht : ∀ Y : r.cat.Ob, W.r ((r.pt (.tape 1)).ob Y) = Y.rk)
    (i : SlotV) {X : r.cat.Ob} {U : r.cat.Cut} (hu : U ≤ X.full) :
    len (W.η.cut ((r.pt i).cut U)) = len U * i.scale := by
  have hi := Map.StrictSub.incl (F := r.pt i) X U (all _) (all _) hu
  have ho : (r.pt i).ob (X.sub U) = ((r.pt i).ob X).sub ((r.pt i).cut U) := by
    have e := congrArg Arr.src hi
    rw [(r.pt i).src_arr, Ob.src_incl, Ob.src_incl] at e
    exact e
  have hb := (r.pt i).cut_le_full (all _) hu
  have rr := rankSub W ((r.pt i).ob X) hb
  change W.r (((r.pt i).ob X).sub ((r.pt i).cut U)) =
    len (W.η.cut ((r.pt i).cut U)) at rr
  rw [← ho] at rr
  have hr : W.r ((r.pt i).ob (X.sub U)) = (X.sub U).rk * i.scale := by
    change W.r ((r.table (X.sub U)).obj i) = (X.sub U).rk * i.scale
    rw [← rackRhoFromTapeR506 r ht (X.sub U)]
    exact (r.property (X.sub U)).toWeakRF.toSharpRF.toPeriodRF.toBaseRF.rank i
  exact rr.symm.trans (hr.trans (by rw [rankOfSubCutR506 hu]))

theorem rackGenericDistanceScaleR506 {W : Coh} [W.Here] {P : GoodSet}
    (r : W.RRack P) [r.cat.Length] [r.cat.Ranked]
    (ht : ∀ Y : r.cat.Ob, W.r ((r.pt (.tape 1)).ob Y) = Y.rk)
    (i : SlotV) {X : r.cat.Ob} {U V : r.cat.Cut}
    (hu : U ≤ X.full) (hv : V ≤ X.full) :
    dist (W.η.cut ((r.pt i).cut U)) (W.η.cut ((r.pt i).cut V)) =
      dist U V * i.scale := by
  let g := fun T : r.cat.Cut => W.η.cut ((r.pt i).cut T)
  have hinf : g (U ⊓ V) = g U ⊓ g V := by
    dsimp [g]
    rw [(r.pt i).cut_inf (all _) hu hv,
      W.η.cut_inf (all _) ((r.pt i).cut_le_full (all _) hu)
        ((r.pt i).cut_le_full (all _) hv)]
  have hsup : g (U ⊔ V) = g U ⊔ g V := by
    dsimp [g]
    rw [(r.pt i).cut_sup, W.η.cut_sup]
  change dist (g U) (g V) = dist U V * i.scale
  rw [Cut.dist_eq, Cut.dist_eq, d1_eq_sub, d1_eq_sub, ← hsup, ← hinf]
  change len (W.η.cut ((r.pt i).cut (U ⊔ V))) -
    len (W.η.cut ((r.pt i).cut (U ⊓ V))) = _
  rw [rackCutLengthScaleR506 r ht i (sup_le hu hv),
    rackCutLengthScaleR506 r ht i (inf_le_left.trans hu)] <;> ring
end Dot3Private
