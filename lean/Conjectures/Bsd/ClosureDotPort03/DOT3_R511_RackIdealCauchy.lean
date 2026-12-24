import Conjectures.Bsd.ClosureDotPort03.DOT3_R510_BalancedRegularLimit
import Conjectures.Bsd.ClosureDotPort03.DOT3_R505_RackCauchyRecovery
import Conjectures.Bsd.ClosureDotPort03.DOT3_R506_RackMeasured
import Conjectures.Bsd.ClosureDotPort03.DOT3_R507_RackPullLength
/-! Actual rack principal-ideal Cauchy receiver; true pull rank/length and naturality. Real supplied rack, specifically constructed Ranked and degree rate remain. No RPack. NEED-PC1. -/
namespace Dot3Private
open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Sheet.Map.Total

private theorem rackSliceEdgeR511 {W : Coh} [W.Here] {P : GoodSet}
    (r : W.RRack P) (X : r.cat.Ob) {U : r.cat.Cut} (hu : U ≤ X.full)
    (e : rfNet.E) :
    (W.η.arr ((r.table X).arr e)).map
      (W.η.cut ((r.pt (rfNet.src e)).cut U)) ≤
      W.η.cut ((r.pt (rfNet.tgt e)).cut U) := by
  let a := X.incl U
  have htgt : a.tgt = X := Ob.tgt_incl ..
  have him : a.im = U := Ob.im_incl hu
  have hhom := r.isHom_raw a
  rw [htgt] at hhom
  have hcomm := hhom.comm e
  change ((r.pt (rfNet.tgt e)).arr a).comp ((r.table a.src).arr e) =
    ((r.table X).arr e).comp ((r.pt (rfNet.src e)).arr a) at hcomm
  have hslice (i : SlotV) : (r.pt i).cut U = ((r.pt i).arr a).im := by
    rw [← mapCutImageR504, him]
  have hraw : ((r.table X).arr e).map ((r.pt (rfNet.src e)).cut U) ≤
      (r.pt (rfNet.tgt e)).cut U := by
    rw [hslice (rfNet.src e), hslice (rfNet.tgt e), ← Arr.im_comp, ← hcomm]
    exact Arr.im_comp_le_im _ _
  have hbound : (r.pt (rfNet.src e)).cut U ≤ ((r.table X).arr e).src.full := by
    rw [(r.valid X e).src]
    exact (r.pt (rfNet.src e)).cut_le_full (all _) hu
  rw [← W.η.cut_map _ _ (all _) (all _) hbound]
  have h := W.η.cut_sup (((r.table X).arr e).map ((r.pt (rfNet.src e)).cut U))
    ((r.pt (rfNet.tgt e)).cut U)
  rw [sup_eq_right.mpr hraw] at h
  exact sup_eq_right.mp h.symm

theorem rackIdealCauchyLimitR511 {W : Coh} [W.Here] [W.Metric] {P : GoodSet}
    [W.KD P] [SlotTheory] [SlotAffine] (r : W.RRack P) :
    letI := rackPullLengthActualR507 r
    ∀ [r.cat.Ranked] (X : r.cat.Ob) {l : Filter r.cat.Cut},
      Cauchy l → l ≤ Filter.principal (Set.Iic X.full) →
      ∀ σ : SlotV → ℝ, (∀ w : ℝ, σ (.tape w) = 0) →
      (∀ i (U : r.cat.Cut), U ≤ X.full → len U * σ i ≤
        W.deg ((r.table X).obj i) (W.η.cut ((r.pt i).cut U))) →
      ∃ T : r.cat.Cut, T ≤ X.full ∧ l ≤ 𝓝 T := by
  letI : r.cat.Length := rackPullLengthActualR507 r
  intro inst X l cf hc σ htape hd
  letI : r.cat.Ranked := inst
  have ht : ∀ Y : r.cat.Ob, W.r ((r.pt (.tape 1)).ob Y) = Y.rk :=
    rackPullRankActualR507 r
  let g := fun (i : SlotV) (U : r.cat.Cut) => W.η.cut ((r.pt i).cut U)
  have hu (i : SlotV) : UniformContinuousOn (g i) (Set.Iic X.full) := by
    apply LipschitzOnWith.uniformContinuousOn (K := ⟨i.scale,i.scale_nonneg⟩)
    refine .of_dist_le_mul fun U hU V hV => ?_
    change dist (g i U) (g i V) ≤ i.scale * dist U V
    exact le_of_eq ((rackGenericDistanceScaleR506 r ht i hU hV).trans (mul_comm ..))
  have hb (i : SlotV) (U : r.cat.Cut) (hU : U ≤ X.full) :
      g i U ≤ (W.η.ob ((r.table X).obj i)).full :=
    W.η.cut_le_full (all _) ((r.pt i).cut_le_full (all _) hU)
  have hrd (i : SlotV) (U : r.cat.Cut) (hU : U ≤ X.full) :
      W.Reg ((r.table X).obj i) (g i U) ∧
      len U * σ i ≤ W.deg ((r.table X).obj i) (g i U) := by
    refine ⟨?_,hd i U hU⟩
    exact ⟨⟨(r.property X).toWeakRF.toSharpRF.toPeriodRF.toBaseRF.bundle i,
      hb i U hU⟩,(r.pt i).cut U,(r.pt i).cut_le_full (all _) hU,rfl⟩
  have hlen (i : SlotV) (U : r.cat.Cut) (hU : U ≤ X.full) :
      len (g i U) = len U * i.scale := rackCutLengthScaleR506 r ht i hU
  have hs (e : rfNet.E) (U : r.cat.Cut) (hU : U ≤ X.full) :
      (W.η.arr ((r.table X).arr e)).map (g (rfNet.src e) U) ≤
        g (rfNet.tgt e) U := rackSliceEdgeR511 r X hU e
  obtain ⟨V,z,hv,hr,_hlen,hbal⟩ := balancedGenericRegularLimitR510
    (r.property X) cf X.full hc g σ hu hb hrd hlen htape hs
  apply recoverRackCauchyLimitR505 r hc V hr hv hbal
  intro U T hU hT
  simpa [SlotV.scale_tape] using rackGenericDistanceScaleR506 r ht (.tape 1) hU hT
end Dot3Private
