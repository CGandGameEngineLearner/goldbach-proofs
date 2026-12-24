import Conjectures.Bsd.ClosureDotPort03.DOT3_R518_ZeroRFLaws
import Conjectures.Bsd.ClosureP15RRightNeutral
/-! Actual zero bundle, neutral, degree, tape and defect from Slot/Ops/Plus 87435137. NEED-PC1. -/
namespace Dot3Private
open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
theorem bundleZeroR519 (W : Coh) : W.Bundle 0 := by
  apply (W.bundle_iff _).mpr
  intro U hU _
  rw [Ob.full_zero] at hU
  exact le_bot_iff.mp hU

theorem degreeZeroR519 (W : Coh) : W.d 0 = 0 := by
  change W.charge.eval (0 : W.C.Ob).full = 0
  rw [Ob.full_zero,W.charge.zero]

private theorem etaZeroFullR523 (W : Coh) : (W.η.ob (0 : W.C.Ob)).full = ⊥ := by
  have h : W.η.cut (0 : W.C.Ob).full = (W.η.ob (0 : W.C.Ob)).full :=
    Sheet.Map.PP.full (F:=W.η) (0 : W.C.Ob) (Sheet.Map.Total.all _)
  rw [Ob.full_zero, ClosureP02DomChargeSpecAux.cut_bot W.η] at h
  exact h.symm

theorem rankZeroR519 (W : Coh) : W.r 0 = 0 := by
  change len (W.η.ob (0 : W.C.Ob)).full = 0
  rw [etaZeroFullR523 W]
  exact (Length.charge W.G).zero

theorem neutralZeroR519 (W : Coh) : W.Neutral 0 := by
  refine Coh.neutral_iff.mpr ⟨bundleZeroR519 W,degreeZeroR519 W,?_⟩
  intro X hx
  have h : X ≤ (W.η.ob (0 : W.C.Ob)).full := hx.le
  rw [etaZeroFullR523 W] at h
  have e : X = ⊥ := le_bot_iff.mp h
  rw [e,RNeutral.empty_deg (bundleZeroR519 W)]

private theorem zeroPlusFullBotR519 (C : Sheet) :
    (HasPlus.plus (0 : C.Ob) 0).full = ⊥ := by
  apply bot_unique
  intro x hx
  change x ∈ C.fiber (C.plus 0 0) at hx
  have a : C.fst (0 : C.Ob) 0 x ∈ C.fiber (0 : C.Ob) := C.tgt_rule (C.fst_rule 0 0) x
  have b : C.snd (0 : C.Ob) 0 x ∈ C.fiber (0 : C.Ob) := C.tgt_rule (C.snd_rule 0 0) x
  have z : C.fiber (0 : C.Ob) = ⊥ := C.fiber_zero
  rw [z] at a b
  have ha : C.fst 0 0 x = 0 := AddSubgroup.mem_bot.mp a
  have hb : C.snd 0 0 x = 0 := AddSubgroup.mem_bot.mp b
  have ep : C.pr (C.plus 0 0) x = x := C.pr_self (C.plus 0 0) hx
  have e := C.pair_fst_snd 0 0 x
  rw [ha,hb,map_zero,map_zero,zero_add,ep] at e
  exact AddSubgroup.mem_bot.mpr e.symm

private theorem isoOfZeroFullR519 {C : Sheet} {f : C.Arr}
    (hs : f.src.full = ⊥) (ht : f.tgt.full = ⊥) : f.Iso := by
  refine ⟨le_bot_iff.mp (f.ker_le_full.trans hs.le),le_antisymm f.im_le_full ?_⟩
  rw [ht]
  exact bot_le

theorem tapeZeroR519 (W : Coh) (P : GoodSet) : (0 : W.C.Radial).IsTape P := by
  refine ⟨(rfLawsZeroR518 W.C P).tape_laws, ?_, ?_, ?_⟩
  · intro w
    exact neutralZeroR519 W
  · intro w
    change W.r (0 : W.C.Ob) = W.r 0 * max w 0
    rw [rankZeroR519 W,zero_mul]
  · intro p q hp hq hpq u v hu hv
    apply isoOfZeroFullR519
    · change (HasPlus.plus (0 : W.C.Ob) 0).full = ⊥
      exact zeroPlusFullBotR519 W.C
    · change (0 : W.C.Ob).full = ⊥
      exact Ob.full_zero

theorem defectZeroR519 (W : Coh) [W.Here] (B : Box) (w : ℝ) :
    (0 : W.C.RF).defect B w = 0 := by
  have hker : (0 : W.C.RF).evalKer B w = ⊥ := by
    apply le_bot_iff.mp
    have h := Arr.ker_le_full (W.η.arr ((0 : W.C.RF).eval B w))
    rw [W.η.src_arr] at h
    change (0 : W.C.RF).evalKer B w ≤ (W.η.ob (0 : W.C.Ob)).full at h
    rw [etaZeroFullR523 W] at h
    exact h
  change W.d (0 : W.C.Ob) + W.deg 0 ((0 : W.C.RF).evalKer B w) = 0
  rw [hker,degreeZeroR519 W,RNeutral.empty_deg (bundleZeroR519 W),add_zero]
end Dot3Private
