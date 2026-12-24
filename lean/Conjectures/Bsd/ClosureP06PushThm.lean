import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07Phase2Sig
import Conjectures.Bsd.ClosureP06PushThm.CohProps
import Conjectures.Bsd.ClosureP06PushThm.RFTransport
import Conjectures.Bsd.ClosureP06PushThm.SpecAndTransport

noncomputable section

namespace Conjectures.Bsd.ClosureP06PushThm.P06Push

open Set Filter MeasureTheory
open scoped Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet.Map.Total

/-! ## Section 6: PushLaw, RightLaw, PushThm, and Main Theorem -/

section MainAssembly

variable [EvalTheory]

private lemma push_slotKer {W V : Coh} [W.Here] [V.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} (h : F.Valid) (f : Coh.Strong W V) [f.toMap.Here]
    (B : Box) (w : ℝ) (P : Profile G) :
    (F.push f).slotKer B w P = f.g.cut (F.slotKer B w P) := by
  unfold PhaseRF.slotKer
  haveI : Nonempty (Icc 0 B.h) := ⟨⟨0, left_mem_Icc.mpr B.h_nonneg⟩⟩
  have hU : ∀ s : Icc 0 B.h, (F.check B w P s.1).ker ≤ (W.η.ob (F.fam.S B w)).full := fun s => by
    have hsrc : (F.check B w P s.1).src = W.η.ob (F.fam.S B w) := by
      unfold PhaseRF.check
      rw [Arr.src_comp, W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B (B.box s.1) w).src]
    rw [← hsrc]
    exact Arr.ker_le_full _
  rw [cut_iInf_push f (A := W.η.ob (F.fam.S B w)) _ hU]
  congr 1
  funext s
  unfold PhaseRF.check
  have hmid : (W.η.arr (F.fam.res B (B.box s.1) w)).tgt =
      (F.proj (B.box s.1) w (B.zone P s.1)).src := by
    rw [W.η.tgt_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B (B.box s.1) w).tgt,
      F.src_proj]
  change ((f.g.arr (F.proj (B.box s.1) w (B.zone P s.1))).comp
    (V.η.arr (f.c.arr (F.fam.res B (B.box s.1) w)))).ker =
    f.g.cut ((F.proj (B.box s.1) w (B.zone P s.1)).comp (W.η.arr (F.fam.res B (B.box s.1) w))).ker
  rw [f.toMap.eta_arr, ← map_arr_comp f.g _ _ hmid, map_cut_ker f.g]

private lemma push_ker {W V : Coh} [W.Here] [V.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} (h : F.Valid) (f : Coh.Strong W V) [f.toMap.Here]
    (w : ℝ) (P : Profile G) :
    (F.push f).ker w P = f.g.cut (F.ker w P) := by
  unfold PhaseRF.ker
  haveI : Nonempty Box := box_nonempty
  have hU : ∀ B : Box, (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) ≤
      (W.η.ob (F.fam.T w)).full := fun B => by
    have hsrc : (W.η.arr (F.fam.eval B w)).src = W.η.ob (F.fam.T w) := by
      rw [W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.eval B w).src]
    rw [← hsrc]
    exact Arr.comap_le_full _ _
  rw [cut_iInf_push f (A := W.η.ob (F.fam.T w)) _ hU]
  congr 1
  funext B
  have hslot_le : F.slotKer B w P ≤ (W.η.arr (F.fam.eval B w)).tgt.full := by
    rw [W.η.tgt_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.eval B w).tgt]
    have hbdd : BddBelow (range fun s : Icc 0 B.h => (F.check B w P s.1).ker) :=
      ⟨⊥, by rintro _ ⟨s, rfl⟩; exact bot_le⟩
    have h0 : (F.check B w P 0).ker ≤ (W.η.ob (F.fam.S B w)).full := by
      have hsrc : (F.check B w P 0).src = W.η.ob (F.fam.S B w) := by
        unfold PhaseRF.check
        rw [Arr.src_comp, W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B (B.box 0) w).src]
      rw [← hsrc]
      exact Arr.ker_le_full _
    exact (ciInf_le hbdd ⟨0, left_mem_Icc.mpr B.h_nonneg⟩).trans h0
  change (V.η.arr (f.c.arr (F.fam.eval B w))).comap ((F.push f).slotKer B w P) =
    f.g.cut ((W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P))
  rw [push_slotKer h f B w P, f.toMap.eta_arr, map_cut_comap f.g _ hslot_le]

private lemma push_cutCost {W V : Coh} [W.Here] [V.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} (f : Coh.Strong W V)
    {X : W.C.Ob} {K : W.G.Cut} (hX : W.Bundle X) (hK : K ≤ (W.η.ob X).full) :
    (F.push f).cutCost (f.c.ob X) (f.g.cut K) = F.cutCost X K := by
  unfold PhaseRF.cutCost
  by_cases hr : W.Reg X K
  · have hr' : V.Reg (f.c.ob X) (f.g.cut K) := map_reg f.toMap hr
    rw [dite_eq_left hr', dite_eq_left hr]
    have hrho : (F.push f).fam.ρ = F.fam.ρ := by
      change V.r (f.c.ob (F.fam.T 1)) = W.r (F.fam.T 1)
      unfold Coh.r
      rw [f.toMap.eta_ob]
      exact f.toMap.rk _
    rw [f.toMap.d X, map_deg f.toMap hr, hrho]
  · have hr' : ¬ V.Reg (f.c.ob X) (f.g.cut K) := by rwa [strong_reg_iff f hX hK]
    rw [dite_eq_right hr', dite_eq_right hr]

private lemma push_law {W V : Coh} [W.Here] [V.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} (h : F.Valid) (f : Coh.Strong W V) [f.toMap.Here] :
    F.PushLaw f := by
  have hslot : ∀ B w P, (F.push f).slotKer B w P = f.g.cut (F.slotKer B w P) := push_slotKer h f
  have hker : ∀ w P, (F.push f).ker w P = f.g.cut (F.ker w P) := push_ker h f
  have hslot_le : ∀ B w P, F.slotKer B w P ≤ (W.η.ob (F.fam.S B w)).full := fun B w P => by
    have hbdd : BddBelow (range fun s : Icc 0 B.h => (F.check B w P s.1).ker) :=
      ⟨⊥, by rintro _ ⟨s, rfl⟩; exact bot_le⟩
    have h0 : (F.check B w P 0).ker ≤ (W.η.ob (F.fam.S B w)).full := by
      have hsrc : (F.check B w P 0).src = W.η.ob (F.fam.S B w) := by
        unfold PhaseRF.check
        rw [Arr.src_comp, W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B (B.box 0) w).src]
      rw [← hsrc]
      exact Arr.ker_le_full _
    exact (ciInf_le hbdd ⟨0, left_mem_Icc.mpr B.h_nonneg⟩).trans h0
  have hker_le : ∀ w P, F.ker w P ≤ (W.η.ob (F.fam.T w)).full := fun w P => by
    haveI : Nonempty Box := box_nonempty
    obtain ⟨B₀⟩ := ‹Nonempty Box›
    have hbdd : BddBelow (range fun B : Box => (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P)) :=
      ⟨⊥, by rintro _ ⟨B, rfl⟩; exact bot_le⟩
    have h0 : (W.η.arr (F.fam.eval B₀ w)).comap (F.slotKer B₀ w P) ≤ (W.η.ob (F.fam.T w)).full := by
      have hsrc : (W.η.arr (F.fam.eval B₀ w)).src = W.η.ob (F.fam.T w) := by
        rw [W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.eval B₀ w).src]
      rw [← hsrc]
      exact Arr.comap_le_full _ _
    exact (ciInf_le hbdd B₀).trans h0
  have hcharge : ∀ B w P, (F.push f).charge B w P = F.charge B w P := fun B w P => by
    unfold PhaseRF.charge
    rw [hslot B w P]
    exact push_cutCost f (h.rf.toSharpRF.toPeriodRF.toBaseRF.bundle_S B w) (hslot_le B w P)
  have hh : ∀ w P, (F.push f).h w P = F.h w P := fun w P => by
    unfold PhaseRF.h
    rw [hker w P]
    exact push_cutCost f (h.rf.toSharpRF.toPeriodRF.toBaseRF.bundle_T w) (hker_le w P)
  have hreg : ∀ P, (F.push f).Regular P ↔ F.Regular P := fun P => by
    constructor <;> intro hr
    · refine ⟨fun B w => ?_⟩
      rw [← F.charge_ne_top, ← hcharge B w P]
      exact (F.push f).charge_ne_top.mpr (hr.reg B w)
    · refine ⟨fun B w => ?_⟩
      rw [← (F.push f).charge_ne_top, hcharge B w P]
      exact F.charge_ne_top.mpr (hr.reg B w)
  have htest : ∀ P, (F.push f).Test P ↔ F.Test P := fun P =>
    ⟨fun ht => ⟨(hreg P).mp ht.regular, ht.lsc⟩, fun ht => ⟨(hreg P).mpr ht.regular, ht.lsc⟩⟩
  have hsep : (F.push f).Separates ↔ F.Separates := by
    unfold PhaseRF.Separates
    have hfn : (fun B => (F.push f).charge B 0) = (fun B => F.charge B 0) := by
      funext B P; exact hcharge B 0 P
    rw [hfn]
  have hrho : (F.push f).fam.ρ = F.fam.ρ := by
    change V.r (f.c.ob (F.fam.T 1)) = W.r (F.fam.T 1)
    unfold Coh.r
    rw [f.toMap.eta_ob]
    exact f.toMap.rk _
  have hH : PreservesRF f.c 1 := strong_preservesRF f
  have hvalid : (F.push f).Valid := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, preservesRF_weakRF hH h.rf, ?_⟩
    · rw [hrho]; exact h.ρ_pos
    · intro B w
      change f.g.arr (F.proj B w univ) = (V.η.ob (f.c.ob (F.fam.S B w))).id
      rw [h.proj_univ B w, f.toMap.eta_ob, map_arr_id f.g]
    · intro B w m hm
      change f.g.arr (F.proj B w mᶜ) = (V.η.ob (f.c.ob (F.fam.S B w))).id - f.g.arr (F.proj B w m)
      have hpar : (W.η.ob (F.fam.S B w)).id.Par (F.proj B w m) :=
        ⟨(Ob.src_id _).trans (F.src_proj B w m).symm, (Ob.tgt_id _).trans (F.tgt_proj B w m).symm⟩
      rw [h.proj_compl B w hm, map_arr_sub f.g hpar, map_arr_id f.g, f.toMap.eta_ob]
    · intro B w m n hm hn
      change f.g.arr (F.proj B w (m ∩ n)) = (f.g.arr (F.proj B w m)).comp (f.g.arr (F.proj B w n))
      rw [h.proj_inter B w hm hn, map_arr_comp f.g _ _ ((F.tgt_proj B w n).trans (F.src_proj B w m).symm)]
    · intro B w m hm
      change len (f.g.arr (F.proj B w m)) = (F.push f).fam.ρ * F.intensity.m (B.profile.piece m)
      rw [hrho, ← h.len_proj B w hm]
      change len (f.g.arr (F.proj B w m)).im = len (F.proj B w m).im
      rw [← map_cut_im f.g]
      exact map_len_cut f.toMap (F.proj B w m).im_le_full
    · intro B A w m hm
      have h1 : (W.η.arr (F.fam.res B A w)).tgt = (F.proj A w m).src := by
        rw [W.η.tgt_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B A w).tgt, F.src_proj]
      have h2 : (F.proj B w m).tgt = (W.η.arr (F.fam.res B A w)).src := by
        rw [F.tgt_proj, W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B A w).src]
      change (f.g.arr (F.proj A w m)).comp (V.η.arr (f.c.arr (F.fam.res B A w))) =
        (V.η.arr (f.c.arr (F.fam.res B A w))).comp (f.g.arr (F.proj B w m))
      rw [f.toMap.eta_arr, ← map_arr_comp f.g _ _ h1, ← map_arr_comp f.g _ _ h2, h.proj_res B A w hm]
    · intro B p u v m hm
      have h1 : (W.η.arr ((F.fam.slot B).rad p u v)).tgt = (F.proj B v m).src := by
        rw [W.η.tgt_arr, ((h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.slot_laws B).valid.rad p u v).tgt, F.src_proj]
      have h2 : (F.proj B u m).tgt = (W.η.arr ((F.fam.slot B).rad p u v)).src := by
        rw [F.tgt_proj, W.η.src_arr, ((h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.slot_laws B).valid.rad p u v).src]
      change (f.g.arr (F.proj B v m)).comp (V.η.arr (f.c.arr ((F.fam.slot B).rad p u v))) =
        (V.η.arr (f.c.arr ((F.fam.slot B).rad p u v))).comp (f.g.arr (F.proj B u m))
      rw [f.toMap.eta_arr, ← map_arr_comp f.g _ _ h1, ← map_arr_comp f.g _ _ h2, h.proj_rad B p u v hm]
    · intro p d hp hd B w m hm
      obtain ⟨g, hg⟩ := h.specializable hp hd B w hm
      exact ⟨f.c.arr g, push_specializes f hg⟩
  have hseeded : ∀ {R}, F.Seeded R → (F.push f).Seeded (R.push f) := fun {R} hs => by
    refine ⟨hvalid, ⟨?_⟩, hsep.mpr hs.separates⟩
    intro p d hp hd ω B A hc n hn w m hm
    have hm' : MeasurableSet ((· * ((R.push f).α ⟨⟨p, hp⟩, ω⟩ ^ n)⁻¹) ⁻¹' m) :=
      hm.preimage (continuous_id.mul continuous_const).measurable
    have hlocA := push_loc h f hp hd A w hm
    have hlocB := push_loc h f hp hd B w hm'
    have hcross : (F.push f).fam.cross p d B A w = f.c.arr (F.fam.cross p d B A w) :=
      preservesRF_cross hH h.rf hp hd hc w
    have hlocA_on : (F.loc p d A w m).On ((W.place (some p)).red d (F.fam.S A w))
        ((W.place (some p)).red d (F.fam.S A w)) := by
      obtain ⟨g, hg⟩ := h.specializable hp hd A w hm
      unfold PhaseRF.loc
      rw [shadow_eq hg]; exact hg.on'
    have hlocB_on : (F.loc p d B w ((· * ((R.push f).α ⟨⟨p, hp⟩, ω⟩ ^ n)⁻¹) ⁻¹' m)).On
        ((W.place (some p)).red d (F.fam.S B w)) ((W.place (some p)).red d (F.fam.S B w)) := by
      obtain ⟨g, hg⟩ := h.specializable hp hd B w hm'
      unfold PhaseRF.loc
      rw [shadow_eq hg]; exact hg.on'
    have hcr_on := F.fam.cross_on p d B A w
    let D := (F.loc p d A w m).comp (F.fam.cross p d B A w) -
      (F.fam.cross p d B A w).comp (F.loc p d B w ((· * ((R.push f).α ⟨⟨p, hp⟩, ω⟩ ^ n)⁻¹) ⁻¹' m))
    have hparD : ((F.loc p d A w m).comp (F.fam.cross p d B A w)).Par
        ((F.fam.cross p d B A w).comp (F.loc p d B w ((· * ((R.push f).α ⟨⟨p, hp⟩, ω⟩ ^ n)⁻¹) ⁻¹' m))) :=
      ⟨by rw [Arr.src_comp, Arr.src_comp, hcr_on.src, hlocB_on.src],
       by rw [Arr.tgt_comp, Arr.tgt_comp, hlocA_on.tgt, hcr_on.tgt]⟩
    have hD_eq : ((F.push f).loc p d A w m).comp ((F.push f).fam.cross p d B A w) -
        ((F.push f).fam.cross p d B A w).comp ((F.push f).loc p d B w
          ((· * ((R.push f).α ⟨⟨p, hp⟩, ω⟩ ^ n)⁻¹) ⁻¹' m)) = f.c.arr D := by
      rw [hlocA, hlocB, hcross,
        ← map_arr_comp f.c _ _ (hcr_on.tgt.trans hlocA_on.src.symm),
        ← map_arr_comp f.c _ _ (hlocB_on.tgt.trans hcr_on.src.symm),
        ← map_arr_sub f.c hparD]
    rw [hD_eq]
    change ω.len (f.c.arr D).im = 0
    rw [← map_cut_im f.c]
    have hD_tgt : D.tgt = (W.place (some p)).red d (F.fam.S A w) := by
      unfold D; change ((F.loc p d A w m).comp (F.fam.cross p d B A w)).tgt = _
      rw [Arr.tgt_comp, hlocA_on.tgt]
    have hD_im_le : D.im ≤ ((W.place (some p)).red d (F.fam.S A w)).full := hD_tgt ▸ D.im_le_full
    rw [← f.toMap.len_eval (r := some p) ω (local_red (W.place (some p)) hd (F.fam.S A w)) hD_im_le]
    exact hs.transport.loc_cross hp hd (f.toMap.eval (some p) ω) hc hn w hm
  have hprefull : ∀ {R}, F.Prefull R → (F.push f).Prefull (R.push f) := fun {R} hp => by
    refine ⟨hseeded hp.toSeeded, ?_, hp.haar, ?_⟩
    · unfold Rotation.Haar
      rw [funext (push_rotation_window R f)]
      exact hp.rotation_haar
    · intro w P
      rw [hker w P, hrho, map_len_cut f.toMap (hker_le w P)]
      exact hp.interpolates w P
  exact ⟨hslot, hker, hcharge, hh, hreg, htest, hsep, hseeded, hprefull,
    fun hr => ⟨hprefull hr.toPrefull, preservesRF_isRF hH hr.isRF⟩⟩

private lemma right_slotKer {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} (h : F.Valid) {A : W.C.Ob} (B : Box) (w : ℝ) (P : Profile G) :
    (F.right A).slotKer B w P = F.slotKer B w P * (W.η.ob A).full := by
  unfold PhaseRF.slotKer
  haveI : Nonempty (Icc 0 B.h) := ⟨⟨0, left_mem_Icc.mpr B.h_nonneg⟩⟩
  have hU : ∀ s : Icc 0 B.h, (F.check B w P s.1).ker ≤ (W.η.ob (F.fam.S B w)).full := fun s => by
    have hsrc : (F.check B w P s.1).src = W.η.ob (F.fam.S B w) := by
      unfold PhaseRF.check
      rw [Arr.src_comp, W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B (B.box s.1) w).src]
    rw [← hsrc]
    exact Arr.ker_le_full _
  rw [mul_iInf_right (A := W.η.ob (F.fam.S B w)) _ hU]
  congr 1
  funext s
  unfold PhaseRF.check
  have hmid : (W.η.arr (F.fam.res B (B.box s.1) w)).tgt =
      (F.proj (B.box s.1) w (B.zone P s.1)).src := by
    rw [W.η.tgt_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B (B.box s.1) w).tgt,
      F.src_proj]
  change ((F.proj (B.box s.1) w (B.zone P s.1) * (W.η.ob A).id).comp
    (W.η.arr (F.fam.res B (B.box s.1) w * A.id))).ker =
    ((F.proj (B.box s.1) w (B.zone P s.1)).comp (W.η.arr (F.fam.res B (B.box s.1) w))).ker *
      (W.η.ob A).full
  rw [eta_right, ← comp_right hmid (W.η.ob A), ker_right _ (Biexact.flat _)]

private lemma right_ker {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} (h : F.Valid) {A : W.C.Ob} (w : ℝ) (P : Profile G) :
    (F.right A).ker w P = F.ker w P * (W.η.ob A).full := by
  unfold PhaseRF.ker
  haveI : Nonempty Box := box_nonempty
  have hU : ∀ B : Box, (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) ≤
      (W.η.ob (F.fam.T w)).full := fun B => by
    have hsrc : (W.η.arr (F.fam.eval B w)).src = W.η.ob (F.fam.T w) := by
      rw [W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.eval B w).src]
    rw [← hsrc]
    exact Arr.comap_le_full _ _
  rw [mul_iInf_right (A := W.η.ob (F.fam.T w)) _ hU]
  congr 1
  funext B
  have hslot_le : F.slotKer B w P ≤ (W.η.arr (F.fam.eval B w)).tgt.full := by
    rw [W.η.tgt_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.eval B w).tgt]
    have hbdd : BddBelow (range fun s : Icc 0 B.h => (F.check B w P s.1).ker) :=
      ⟨⊥, by rintro _ ⟨s, rfl⟩; exact bot_le⟩
    have h0 : (F.check B w P 0).ker ≤ (W.η.ob (F.fam.S B w)).full := by
      have hsrc : (F.check B w P 0).src = W.η.ob (F.fam.S B w) := by
        unfold PhaseRF.check
        rw [Arr.src_comp, W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B (B.box 0) w).src]
      rw [← hsrc]
      exact Arr.ker_le_full _
    exact (ciInf_le hbdd ⟨0, left_mem_Icc.mpr B.h_nonneg⟩).trans h0
  change (W.η.arr (F.fam.eval B w * A.id)).comap ((F.right A).slotKer B w P) =
    (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) * (W.η.ob A).full
  rw [right_slotKer h B w P, eta_right, comap_mul_id_ranked _ _ hslot_le]

private lemma right_cutCost {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} {A : W.C.Ob} (ha : W.Neutral A) (hp : 0 < W.r A)
    {X : W.C.Ob} {K : W.G.Cut} (hX : W.Bundle X) (hK : K ≤ (W.η.ob X).full) :
    (F.right A).cutCost (X * A) (K * (W.η.ob A).full) = F.cutCost X K := by
  unfold PhaseRF.cutCost
  by_cases hr : W.Reg X K
  · have hr' : W.Reg (X * A) (K * (W.η.ob A).full) := right_reg hr ha.bundle
    rw [dite_eq_left hr', dite_eq_left hr]
    have hrho : (F.right A).fam.ρ = F.fam.ρ * W.r A := rank_mul (F.fam.T 1) A
    rw [d_right_neutral ha X, right_deg hr ha, hrho]
    congr 1
    field_simp [hp.ne']
  · have hr' : ¬ W.Reg (X * A) (K * (W.η.ob A).full) := by rwa [right_reg_iff hX hK ha hp]
    rw [dite_eq_right hr', dite_eq_right hr]

private lemma right_law {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} (h : F.Valid) {A : W.C.Ob} (ha : W.Neutral A) (hp : 0 < W.r A) :
    F.RightLaw A := by
  have hslot : ∀ B w P, (F.right A).slotKer B w P = F.slotKer B w P * (W.η.ob A).full :=
    right_slotKer h
  have hker : ∀ w P, (F.right A).ker w P = F.ker w P * (W.η.ob A).full := right_ker h
  have hslot_le : ∀ B w P, F.slotKer B w P ≤ (W.η.ob (F.fam.S B w)).full := fun B w P => by
    have hbdd : BddBelow (range fun s : Icc 0 B.h => (F.check B w P s.1).ker) :=
      ⟨⊥, by rintro _ ⟨s, rfl⟩; exact bot_le⟩
    have h0 : (F.check B w P 0).ker ≤ (W.η.ob (F.fam.S B w)).full := by
      have hsrc : (F.check B w P 0).src = W.η.ob (F.fam.S B w) := by
        unfold PhaseRF.check
        rw [Arr.src_comp, W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B (B.box 0) w).src]
      rw [← hsrc]
      exact Arr.ker_le_full _
    exact (ciInf_le hbdd ⟨0, left_mem_Icc.mpr B.h_nonneg⟩).trans h0
  have hker_le : ∀ w P, F.ker w P ≤ (W.η.ob (F.fam.T w)).full := fun w P => by
    haveI : Nonempty Box := box_nonempty
    obtain ⟨B₀⟩ := ‹Nonempty Box›
    have hbdd : BddBelow (range fun B : Box => (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P)) :=
      ⟨⊥, by rintro _ ⟨B, rfl⟩; exact bot_le⟩
    have h0 : (W.η.arr (F.fam.eval B₀ w)).comap (F.slotKer B₀ w P) ≤ (W.η.ob (F.fam.T w)).full := by
      have hsrc : (W.η.arr (F.fam.eval B₀ w)).src = W.η.ob (F.fam.T w) := by
        rw [W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.eval B₀ w).src]
      rw [← hsrc]
      exact Arr.comap_le_full _ _
    exact (ciInf_le hbdd B₀).trans h0
  have hcharge : ∀ B w P, (F.right A).charge B w P = F.charge B w P := fun B w P => by
    unfold PhaseRF.charge
    rw [hslot B w P]
    exact right_cutCost ha hp (h.rf.toSharpRF.toPeriodRF.toBaseRF.bundle_S B w) (hslot_le B w P)
  have hh : ∀ w P, (F.right A).h w P = F.h w P := fun w P => by
    unfold PhaseRF.h
    rw [hker w P]
    exact right_cutCost ha hp (h.rf.toSharpRF.toPeriodRF.toBaseRF.bundle_T w) (hker_le w P)
  have hreg : ∀ P, (F.right A).Regular P ↔ F.Regular P := fun P => by
    constructor <;> intro hr
    · refine ⟨fun B w => ?_⟩
      rw [← F.charge_ne_top, ← hcharge B w P]
      exact (F.right A).charge_ne_top.mpr (hr.reg B w)
    · refine ⟨fun B w => ?_⟩
      rw [← (F.right A).charge_ne_top, hcharge B w P]
      exact F.charge_ne_top.mpr (hr.reg B w)
  have htest : ∀ P, (F.right A).Test P ↔ F.Test P := fun P =>
    ⟨fun ht => ⟨(hreg P).mp ht.regular, ht.lsc⟩, fun ht => ⟨(hreg P).mpr ht.regular, ht.lsc⟩⟩
  have hsep : (F.right A).Separates ↔ F.Separates := by
    unfold PhaseRF.Separates
    have hfn : (fun B => (F.right A).charge B 0) = (fun B => F.charge B 0) := by
      funext B P; exact hcharge B 0 P
    rw [hfn]
  have hrho : (F.right A).fam.ρ = F.fam.ρ * W.r A := rank_mul (F.fam.T 1) A
  have hH : PreservesRF (rightMap A) (W.r A) := right_preservesRF ha
  have hvalid : (F.right A).Valid := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, preservesRF_weakRF hH h.rf, ?_⟩
    · rw [hrho]; exact mul_pos h.ρ_pos hp
    · intro B w
      change F.proj B w univ * (W.η.ob A).id = (W.η.ob (F.fam.S B w * A)).id
      rw [h.proj_univ B w, ob_mul_eta, Tensor.id_mul]
    · intro B w m hm
      change F.proj B w mᶜ * (W.η.ob A).id =
        (W.η.ob (F.fam.S B w * A)).id - F.proj B w m * (W.η.ob A).id
      have hpar : (W.η.ob (F.fam.S B w)).id.Par (F.proj B w m) :=
        ⟨(Ob.src_id _).trans (F.src_proj B w m).symm, (Ob.tgt_id _).trans (F.tgt_proj B w m).symm⟩
      rw [h.proj_compl B w hm, sub_right hpar (W.η.ob A), ob_mul_eta, Tensor.id_mul]
    · intro B w m n hm hn
      change F.proj B w (m ∩ n) * (W.η.ob A).id =
        (F.proj B w m * (W.η.ob A).id).comp (F.proj B w n * (W.η.ob A).id)
      rw [h.proj_inter B w hm hn, comp_right ((F.tgt_proj B w n).trans (F.src_proj B w m).symm)]
    · intro B w m hm
      change len (F.proj B w m * (W.η.ob A).id) = (F.right A).fam.ρ * F.intensity.m (B.profile.piece m)
      change len (F.proj B w m * (W.η.ob A).id).im = _
      rw [im_right, ProductLength.len_mul (F.proj B w m).im_le_full le_rfl, Ob.len_full,
        show len (F.proj B w m).im = len (F.proj B w m) from rfl, h.len_proj B w hm, hrho]
      change F.fam.ρ * F.intensity.m (B.profile.piece m) * W.r A =
        F.fam.ρ * W.r A * F.intensity.m (B.profile.piece m)
      ring
    · intro B A' w m hm
      have h1 : (W.η.arr (F.fam.res B A' w)).tgt = (F.proj A' w m).src := by
        rw [W.η.tgt_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B A' w).tgt, F.src_proj]
      have h2 : (F.proj B w m).tgt = (W.η.arr (F.fam.res B A' w)).src := by
        rw [F.tgt_proj, W.η.src_arr, (h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid.res B A' w).src]
      change (F.proj A' w m * (W.η.ob A).id).comp (W.η.arr (F.fam.res B A' w * A.id)) =
        (W.η.arr (F.fam.res B A' w * A.id)).comp (F.proj B w m * (W.η.ob A).id)
      rw [eta_right, ← comp_right h1, ← comp_right h2, h.proj_res B A' w hm]
    · intro B p u v m hm
      have h1 : (W.η.arr ((F.fam.slot B).rad p u v)).tgt = (F.proj B v m).src := by
        rw [W.η.tgt_arr, ((h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.slot_laws B).valid.rad p u v).tgt, F.src_proj]
      have h2 : (F.proj B u m).tgt = (W.η.arr ((F.fam.slot B).rad p u v)).src := by
        rw [F.tgt_proj, W.η.src_arr, ((h.rf.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.slot_laws B).valid.rad p u v).src]
      change (F.proj B v m * (W.η.ob A).id).comp (W.η.arr ((F.fam.slot B).rad p u v * A.id)) =
        (W.η.arr ((F.fam.slot B).rad p u v * A.id)).comp (F.proj B u m * (W.η.ob A).id)
      rw [eta_right, ← comp_right h1, ← comp_right h2, h.proj_rad B p u v hm]
    · intro p d hp hd B w m hm
      obtain ⟨g, hg⟩ := h.specializable hp hd B w hm
      exact ⟨g * A.id, right_specializes hg ha.bundle⟩
  have hseeded : ∀ {R}, F.Seeded R → (F.right A).Seeded R := fun {R} hs => by
    refine ⟨hvalid, ⟨?_⟩, hsep.mpr hs.separates⟩
    intro p d hp hd ω B A' hc n hn w m hm
    have hm' : MeasurableSet ((· * (R.α ⟨⟨p, hp⟩, ω⟩ ^ n)⁻¹) ⁻¹' m) :=
      hm.preimage (continuous_id.mul continuous_const).measurable
    have hlocA := right_loc h ha.bundle hp hd A' w hm
    have hlocB := right_loc h ha.bundle hp hd B w hm'
    have hcross : (F.right A).fam.cross p d B A' w = F.fam.cross p d B A' w * A.id :=
      preservesRF_cross hH h.rf hp hd hc w
    have hlocA_on : (F.loc p d A' w m).On ((W.place (some p)).red d (F.fam.S A' w))
        ((W.place (some p)).red d (F.fam.S A' w)) := by
      obtain ⟨g, hg⟩ := h.specializable hp hd A' w hm
      unfold PhaseRF.loc
      rw [shadow_eq hg]; exact hg.on'
    have hlocB_on : (F.loc p d B w ((· * (R.α ⟨⟨p, hp⟩, ω⟩ ^ n)⁻¹) ⁻¹' m)).On
        ((W.place (some p)).red d (F.fam.S B w)) ((W.place (some p)).red d (F.fam.S B w)) := by
      obtain ⟨g, hg⟩ := h.specializable hp hd B w hm'
      unfold PhaseRF.loc
      rw [shadow_eq hg]; exact hg.on'
    have hcr_on := F.fam.cross_on p d B A' w
    let D := (F.loc p d A' w m).comp (F.fam.cross p d B A' w) -
      (F.fam.cross p d B A' w).comp (F.loc p d B w ((· * (R.α ⟨⟨p, hp⟩, ω⟩ ^ n)⁻¹) ⁻¹' m))
    have hparD : ((F.loc p d A' w m).comp (F.fam.cross p d B A' w)).Par
        ((F.fam.cross p d B A' w).comp (F.loc p d B w ((· * (R.α ⟨⟨p, hp⟩, ω⟩ ^ n)⁻¹) ⁻¹' m))) :=
      ⟨by rw [Arr.src_comp, Arr.src_comp, hcr_on.src, hlocB_on.src],
       by rw [Arr.tgt_comp, Arr.tgt_comp, hlocA_on.tgt, hcr_on.tgt]⟩
    have hD_eq : ((F.right A).loc p d A' w m).comp ((F.right A).fam.cross p d B A' w) -
        ((F.right A).fam.cross p d B A' w).comp ((F.right A).loc p d B w
          ((· * (R.α ⟨⟨p, hp⟩, ω⟩ ^ n)⁻¹) ⁻¹' m)) = D * A.id := by
      rw [hlocA, hlocB, hcross,
        ← comp_right (hcr_on.tgt.trans hlocA_on.src.symm),
        ← comp_right (hlocB_on.tgt.trans hcr_on.src.symm),
        ← sub_right hparD A]
    have hD_tgt : D.tgt = (W.place (some p)).red d (F.fam.S A' w) := by
      unfold D; change ((F.loc p d A' w m).comp (F.fam.cross p d B A' w)).tgt = _
      rw [Arr.tgt_comp, hlocA_on.tgt]
    rw [hD_eq, ev_len_arr_right ω (hD_tgt ▸ local_red (W.place (some p)) hd (F.fam.S A' w)) ha.bundle,
      hs.transport.loc_cross hp hd ω hc hn w hm, mul_zero]
  have hprefull : ∀ {R}, F.Prefull R → (F.right A).Prefull R := fun {R} hpre => by
    refine ⟨hseeded hpre.toSeeded, hpre.rotation_haar, hpre.haar, ?_⟩
    intro w P
    rw [hker w P, ProductLength.len_mul (hker_le w P) le_rfl, Ob.len_full, hpre.interpolates w P, hrho]
    change F.fam.ρ * max (w - P.mass) 0 * W.r A = F.fam.ρ * W.r A * max (w - P.mass) 0
    ring
  exact ⟨hslot, hker, hcharge, hh, hreg, htest, hsep, hseeded, hprefull,
    fun hr => ⟨hprefull hr.toPrefull, preservesRF_isRF hH hr.isRF⟩⟩

private theorem pushThm : PhaseRF.PushThm where
  push h f := push_law h f
  right := @fun _ _ _ _ _ h _ ha hp => right_law h ha hp

end MainAssembly

end Conjectures.Bsd.ClosureP06PushThm.P06Push

theorem Conjectures.Bsd.ClosureP06PushThm :
    (∀ [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.SeedC07.PhaseRF.PushThm) := by
  intro _
  exact Conjectures.Bsd.ClosureP06PushThm.P06Push.pushThm

