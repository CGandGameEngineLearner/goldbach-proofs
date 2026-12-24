import Conjectures.Bsd.ClosureDotPort03.DOT3_R519_ZeroTape
import Conjectures.Bsd.ClosureP15RBalancedTestTransport
/-! Actual zero restriction family including base period sharp weak and defect convergence. NEED-PC1. -/
namespace Dot3Private
open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04

private theorem isoZeroEndsR520 {C : Sheet} {f : C.Arr}
    (hs : f.src.full = ⊥) (ht : f.tgt.full = ⊥) : f.Iso := by
  refine ⟨le_bot_iff.mp (f.ker_le_full.trans hs.le),le_antisymm f.im_le_full ?_⟩
  rw [ht]
  exact bot_le

private theorem imZeroSrcR520 {C : Sheet} {f : C.Arr}
    (hs : f.src.full = ⊥) : f.im = ⊥ := by
  rw [Arr.im,hs]
  apply Cut.sg_injective
  change AddSubgroup.map f.run (⊥ : AddSubgroup C.El) = ⊥
  exact AddSubgroup.map_bot _

private theorem redZeroSourceR520 {W : Coh} {v : W.Place} {f : W.C.Arr}
    (hs : f.src.full = ⊥) (d : ℝ) : (v.redArr d f).src.full = ⊥ := by
  unfold Coh.Place.redArr
  rw [Tensor.src_mul,Ob.src_id,Rectangle.full_mul,hs,Rectangle.mul_bot]

private theorem localIsoZeroEndsR520 {W : Coh} {v : W.Place} {f : W.C.Arr}
    (hs : f.src.full = ⊥) (ht : f.tgt.full = ⊥) : v.LocalIso f := by
  intro d hd
  apply isoZeroEndsR520 (redZeroSourceR520 (v := v) hs d)
  unfold Coh.Place.redArr
  rw [Tensor.tgt_mul,Ob.tgt_id,Rectangle.full_mul,ht,Rectangle.mul_bot]

private theorem powerZeroR520 {W : Coh} (v : W.Place) (d : ℝ) :
    v.power d (0 : W.C.Ob) = ⊥ := by
  unfold Coh.Place.power Coh.Place.incoming
  rw [RNeutral.im_right,Ob.full_zero,Rectangle.mul_bot]

theorem baseRFZeroR520 (W : Coh) [W.Here] (P : GoodSet) : (0 : W.C.RF).BaseRF P := by
  refine ⟨rfLawsZeroR518 W.C P,tapeZeroR519 W P,?_,?_,?_⟩
  · intro B w
    exact bundleZeroR519 W
  · intro B w
    change W.r (0 : W.C.Ob) = W.r 0 * B.mass
    rw [rankZeroR519 W,zero_mul]
  · intro p hp h ι inst A part
    let w := h * Conjectures.Bsd.SeedC07.logPrime p
    let s := (0 : W.C.RF).slots A w
    have htot : s.total.full = ⊥ := by
      apply le_bot_iff.mp
      apply BStage.spanInc s
      intro i
      have hs : (s.inc i).src.full = ⊥ := by
        rw [(s.inc_on i).src]
        change (0 : W.C.Ob).full = ⊥
        exact Ob.full_zero
      rw [imZeroSrcR520 hs]
    apply localIsoZeroEndsR520
    · change (0 : W.C.Ob).full = ⊥
      exact Ob.full_zero
    · exact htot

theorem isRFZeroR520 (W : Coh) [W.Here] (P : GoodSet) : (0 : W.C.RF).IsRF P := by
  have per : (0 : W.C.RF).PeriodRF P := by
    refine ⟨baseRFZeroR520 W P,?_⟩
    intro B p q hp hq hn u v hu
    exact localIsoZeroEndsR520 (by change (0 : W.C.Ob).full = ⊥; exact Ob.full_zero)
      (by change (0 : W.C.Ob).full = ⊥; exact Ob.full_zero)
  have sharp : (0 : W.C.RF).SharpRF P := by
    refine ⟨per,?_⟩
    intro B p hp u v hu
    refine ⟨⟨bundleZeroR519 W,bundleZeroR519 W,⟨rfl,rfl⟩,?_⟩,
      B.lowDepth_nonneg p _,B.lowDepth_le_highDepth p (sub_nonneg.mpr hu),?_,?_⟩
    · apply isoZeroEndsR520
      · rw [W.η.src_arr]; change (W.η.ob (0 : W.C.Ob)).full = ⊥
        rw [W.η.ob_zero,Ob.full_zero]
      · rw [W.η.tgt_arr]; change (W.η.ob (0 : W.C.Ob)).full = ⊥
        rw [W.η.ob_zero,Ob.full_zero]
    · change (((0 : W.C.RF).slot B).rad p u v).im ≤ (W.place p).power (B.lowDepth p (v-u)) 0
      rw [powerZeroR520]
      exact (Arr.im_le_full _).trans (by change (0 : W.C.Ob).full ≤ ⊥; rw [Ob.full_zero])
    · change (W.place p).power (B.highDepth p (v-u)) 0 ≤ _
      rw [powerZeroR520]
      exact bot_le
  have weak : (0 : W.C.RF).WeakRF P := by
    refine ⟨sharp,⟨0,?_⟩,?_⟩
    · intro B w
      change W.d 0 ≤ W.r 0 * B.vol * (w + 0 * B.allowance)
      rw [degreeZeroR519 W,rankZeroR519 W] <;> simp
    · intro p hp d hd B A align
      filter_upwards [] with w
      have h := redZeroSourceR520 (v := W.place p)
        (f := (0 : W.C.RF).eval B w) (by change (0 : W.C.Ob).full = ⊥; exact Ob.full_zero) d
      exact (Arr.ker_le_full _).trans (h.le.trans bot_le)
  refine ⟨weak,?_⟩
  intro B
  rw [funext (defectZeroR519 W B)]
  exact tendsto_const_nhds
end Dot3Private
