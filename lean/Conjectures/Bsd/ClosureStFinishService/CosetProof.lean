import Conjectures.Bsd.ClosureExportRadcomStServices
import Conjectures.Bsd.ClosureStFinishService.CheapProof

/-!
Unconditional proof of `Conjectures.Bsd.RadcomSt.CosetService`.
Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`ST/Coset/{Form, Reconstruct, Transport, Provide}.lean`,
`C04/Slot/{Extend, FlowPole}.lean`, `C03/Loc/Loss/Generic.lean`,
and `Cat/Projector.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.CosetProof

open Set Function Filter Topology MeasureTheory
open scoped Quaternion symmDiff
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomSt
open Conjectures.Bsd.ClosureStFinishService.CosetTopo
open Conjectures.Bsd.ClosureStFinishService.KernelBase
open Conjectures.Bsd.ClosureStFinishService.Sigma
open Conjectures.Bsd.ClosureStFinishService.CosetApprox
open Conjectures.Bsd.ClosureStFinishService.LocalAux

/-! ### Projection from complementary clear cuts (Cat/Projector + ST/Coset/Form) -/

private theorem clear_projection {W : Coh} [W.Strict] {A : W.C.Ob} {X Y : W.G.Cut}
    (hx : Clear W A X) (hy : Clear W A Y) (hd : Disjoint X Y)
    (hs : X ⊔ Y = (W.η.ob A).full) :
    ∃ p : W.G.Arr, Arr.On p (W.η.ob A) (W.η.ob A) ∧ Arr.comp p p = p ∧
      p.ker = Y ∧ p.im = X ∧ W.Integral A A p := by
  have j : Disjoint (W.sat A X) (W.sat A Y) := by
    rw [disjoint_iff, ← (reg_sat_inf hx.toReg hy.toReg).1, hd.eq_bot, bundle_sat_bot hx.bundle]
  have b : W.sat A X ⊔ W.sat A Y = A.full := by
    rw [← clear_sat_sup hx hy, hs, sat_full W A]
  let sx := A.sub (W.sat A X)
  let sy := A.sub (W.sat A Y)
  let ix := A.incl (W.sat A X)
  let iy := A.incl (W.sat A Y)
  have hix : Arr.On ix sx A := A.incl_on (W.sat A X)
  have hiy : Arr.On iy sy A := A.incl_on (W.sat A Y)
  let c := Arr.copair ix iy
  have hc_on : Arr.On c (sx.plus sy) A :=
    ⟨(src_copair ix iy).trans (by rw [hix.src, hiy.src]),
     (tgt_copair ix iy).trans hix.tgt⟩
  have hc_mono : c.Mono := by
    refine le_bot_iff.mp fun z hz => ?_
    obtain ⟨hz_m, hz0⟩ := Arr.mem_ker.mp hz
    rw [hc_on.src] at hz_m
    let p1 := sx.fst sy z
    let p2 := sx.snd sy z
    have hsum : ix p1 + iy p2 = 0 := by
      simpa [c, copair_apply (hix.tgt.trans hiy.tgt.symm), hix.src, hiy.src, p1, p2] using hz0
    have heq : ix p1 = -(iy p2) := eq_neg_of_add_eq_zero_left hsum
    have hp1_m : ix p1 ∈ W.sat A X := by
      rw [← Ob.im_incl (reg_sat_le hx.toReg)]; exact ix.apply_mem_im p1
    have hp2_m : iy p2 ∈ W.sat A Y := by
      rw [← Ob.im_incl (reg_sat_le hy.toReg)]; exact iy.apply_mem_im p2
    have hix0 : ix p1 = 0 := mem_cut_bot.mp (j.le_bot ⟨hp1_m, heq ▸ (W.sat A Y).neg_mem hp2_m⟩)
    have hiy0 : iy p2 = 0 := by rw [heq, neg_eq_zero] at hix0; exact hix0
    have hp1_0 : p1 = 0 := mono_inj_on (A.mono_incl _)
      (by rw [Ob.src_incl]; exact (sx.fst sy).apply_mem z)
      (by rw [Ob.src_incl]; exact sx.full.zero_mem)
      (by rwa [map_zero])
    have hp2_0 : p2 = 0 := mono_inj_on (A.mono_incl _)
      (by rw [Ob.src_incl]; exact (sx.snd sy).apply_mem z)
      (by rw [Ob.src_incl]; exact sy.full.zero_mem)
      (by rwa [map_zero])
    have hz_eq := unzip sx sy hz_m
    change zip sx sy p1 p2 = z at hz_eq
    have hzz : zip sx sy 0 0 = 0 := by
      have hu := unzip sx sy (sx.plus sy).full.zero_mem
      rwa [map_zero, map_zero] at hu
    refine mem_cut_bot.mpr ?_
    rw [← hz_eq, hp1_0, hp2_0, hzz]
  have hc_epi : c.Epi := by
    refine le_antisymm (hc_on.tgt ▸ c.im_le_full) ?_
    rw [hc_on.tgt, ← b]
    refine sup_le ?_ ?_
    · rw [← Ob.im_incl (reg_sat_le hx.toReg)]
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Arr.mem_im.mp ha
      refine Arr.mem_im.mpr ⟨sx.inl sy u,
        by rw [hc_on.src]; exact (sx.inl sy).apply_mem u, ?_⟩
      change (Arr.copair ix iy) (sx.inl sy u) = ix u
      rw [copair_apply (hix.tgt.trans hiy.tgt.symm), hix.src, hiy.src]
      have hf1 : sx.fst sy (sx.inl sy u) = u := by
        have := congrArg (fun g : W.C.Arr => g u) (fst_comp_inl sx sy)
        rwa [Arr.comp_apply, Ob.id_apply (by rwa [Ob.src_incl] at hu)] at this
      have hf2 : sx.snd sy (sx.inl sy u) = 0 := by
        have := congrArg (fun g : W.C.Arr => g u) (snd_comp_inl sx sy)
        rwa [Arr.comp_apply, Ob.zero_apply] at this
      rw [hf1, hf2, map_zero, add_zero]
    · rw [← Ob.im_incl (reg_sat_le hy.toReg)]
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Arr.mem_im.mp ha
      refine Arr.mem_im.mpr ⟨sx.inr sy u,
        by rw [hc_on.src]; exact (sx.inr sy).apply_mem u, ?_⟩
      change (Arr.copair ix iy) (sx.inr sy u) = iy u
      rw [copair_apply (hix.tgt.trans hiy.tgt.symm), hix.src, hiy.src]
      have hf1 : sx.fst sy (sx.inr sy u) = 0 := by
        have := congrArg (fun g : W.C.Arr => g u) (fst_comp_inr sx sy)
        rwa [Arr.comp_apply, Ob.zero_apply] at this
      have hf2 : sx.snd sy (sx.inr sy u) = u := by
        have := congrArg (fun g : W.C.Arr => g u) (snd_comp_inr sx sy)
        rwa [Arr.comp_apply, Ob.id_apply (by rwa [Ob.src_incl] at hu)] at this
      rw [hf1, hf2, map_zero, zero_add]
  have hc_iso : c.Iso := ⟨hc_mono, hc_epi⟩
  let fst := sx.fst sy
  let f := Arr.comp ix (Arr.comp fst c.inv)
  have hf_on : Arr.On f A A :=
    ⟨by rw [Arr.src_comp, Arr.src_comp, Arr.src_inv, hc_on.tgt],
     by rw [Arr.tgt_comp, hix.tgt]⟩
  have hf_ix : Arr.comp f ix = ix := by
    have h1 : Arr.comp c (sx.inl sy) = ix :=
      Arr.ext (by rw [Arr.src_comp, src_inl, hix.src]) (by rw [Arr.tgt_comp, hc_on.tgt, hix.tgt])
        fun u => by
          rw [Arr.comp_apply, copair_apply (hix.tgt.trans hiy.tgt.symm), hix.src, hiy.src]
          have hf1 := congrArg (fun g : W.C.Arr => g u) (fst_comp_inl sx sy)
          have hf2 := congrArg (fun g : W.C.Arr => g u) (snd_comp_inl sx sy)
          rw [Arr.comp_apply] at hf1 hf2
          rw [hf1, hf2, Ob.zero_apply, map_zero, add_zero, Arr.apply_id hix.src]
    have h2 : Arr.comp c.inv ix = sx.inl sy := by
      rw [← h1, ← Arr.comp_assoc, iso_inv_comp hc_iso, hc_on.src, Arr.id_comp (tgt_inl sx sy)]
    calc Arr.comp f ix = Arr.comp ix (Arr.comp fst (Arr.comp c.inv ix)) := by
            simp only [f, Arr.comp_assoc]
      _ = Arr.comp ix (Arr.comp fst (sx.inl sy)) := by rw [h2]
      _ = Arr.comp ix sx.id := by rw [fst_comp_inl]
      _ = ix := Arr.comp_id hix.src
  have hf_iy : Arr.comp f iy = sy.zero A := by
    have h1 : Arr.comp c (sx.inr sy) = iy :=
      Arr.ext (by rw [Arr.src_comp, src_inr, hiy.src]) (by rw [Arr.tgt_comp, hc_on.tgt, hiy.tgt])
        fun u => by
          rw [Arr.comp_apply, copair_apply (hix.tgt.trans hiy.tgt.symm), hix.src, hiy.src]
          have hf1 := congrArg (fun g : W.C.Arr => g u) (fst_comp_inr sx sy)
          have hf2 := congrArg (fun g : W.C.Arr => g u) (snd_comp_inr sx sy)
          rw [Arr.comp_apply] at hf1 hf2
          rw [hf1, hf2, Ob.zero_apply, map_zero, zero_add, Arr.apply_id hiy.src]
    have h2 : Arr.comp c.inv iy = sx.inr sy := by
      rw [← h1, ← Arr.comp_assoc, iso_inv_comp hc_iso, hc_on.src, Arr.id_comp (tgt_inr sx sy)]
    calc Arr.comp f iy = Arr.comp ix (Arr.comp fst (Arr.comp c.inv iy)) := by
            simp only [f, Arr.comp_assoc]
      _ = Arr.comp ix (Arr.comp fst (sx.inr sy)) := by rw [h2]
      _ = Arr.comp ix (sy.zero sx) := by rw [fst_comp_inr]
      _ = sy.zero A := by rw [Arr.comp_zero, hix.tgt]
  have hf_im : f.im = W.sat A X := by
    refine le_antisymm ?_ ?_
    · rw [← Ob.im_incl (reg_sat_le hx.toReg)]; exact Arr.im_comp_le_im ix _
    · rw [← Ob.im_incl (reg_sat_le hx.toReg), show A.incl (W.sat A X) = ix from rfl, ← hf_ix]
      exact Arr.im_comp_le_im f ix
  have hf_idem : Arr.comp f f = f := by
    have hfac := comp_into (A.mono_incl (W.sat A X)) (hf_on.tgt.trans hix.tgt.symm)
      (by rw [hf_im, Ob.im_incl (reg_sat_le hx.toReg)])
    calc Arr.comp f f = Arr.comp f (Arr.comp ix (f.into ix)) := by rw [hfac]
      _ = Arr.comp (Arr.comp f ix) (f.into ix) := (Arr.comp_assoc _ _ _).symm
      _ = Arr.comp ix (f.into ix) := by rw [hf_ix]
      _ = f := hfac
  have hf_ker : f.ker = W.sat A Y := by
    refine le_antisymm ?_ ?_
    · intro a ha
      obtain ⟨ha_m, ha0⟩ := Arr.mem_ker.mp ha
      rw [hf_on.src] at ha_m
      have ha_eq : a = c (c.inv a) := by
        have := congrArg (fun u : W.C.Arr => u a) (iso_comp_inv hc_iso)
        rw [Arr.comp_apply, Ob.id_apply (hc_on.tgt.symm ▸ ha_m)] at this
        exact this.symm
      have hp1 : ix (fst (c.inv a)) = 0 := by simpa [f, Arr.comp_apply] using ha0
      have hsnd_m : iy (sx.snd sy (c.inv a)) ∈ W.sat A Y := by
        rw [← Ob.im_incl (reg_sat_le hy.toReg)]
        exact iy.apply_mem_im _
      rw [ha_eq]
      change (Arr.copair ix iy) (c.inv a) ∈ W.sat A Y
      rw [copair_apply (hix.tgt.trans hiy.tgt.symm), hix.src, hiy.src, hp1, zero_add]
      exact hsnd_m
    · rw [← Ob.im_incl (reg_sat_le hy.toReg)]
      intro a ha
      obtain ⟨u, _, rfl⟩ := Arr.mem_im.mp ha
      refine Arr.mem_ker.mpr ⟨by rw [hf_on.src]; have := iy.apply_mem u; rwa [hiy.tgt] at this, ?_⟩
      have := congrArg (fun g : W.C.Arr => g u) hf_iy
      rwa [Arr.comp_apply, Ob.zero_apply] at this
  have h_int : W.Integral A A (W.η.arr f) :=
    ⟨hx.bundle, hx.bundle, ⟨by rw [W.η.src_arr, hf_on.src], by rw [W.η.tgt_arr, hf_on.tgt]⟩,
      ⟨f, hf_on, rfl⟩⟩
  refine ⟨W.η.arr f, ⟨by rw [W.η.src_arr, hf_on.src], by rw [W.η.tgt_arr, hf_on.tgt]⟩, ?_, ?_, ?_, h_int⟩
  · rw [← arr_compT W.η (hf_on.tgt.trans hf_on.src.symm), hf_idem]
  · rw [← cut_kerT W.η f, hf_ker, reg_eta_sat hy.toReg]
  · rw [← cut_imT W.η f, hf_im, reg_eta_sat hx.toReg]

/-! ### Pole rigidity and integral extension (C04/Slot/FlowPole + Extend) -/

private structure CohRat (W : Coh) (A B : W.C.Ob) (p : W.G.Arr) : Prop where
  left : W.Bundle A
  right : W.Bundle B
  hom : Arr.On p (W.η.ob A) (W.η.ob B)
  graph : W.Reg (A.plus B) p.graph

private def cohPole (W : Coh) (A B : W.C.Ob) (p : W.G.Arr) : ℝ :=
  W.d A - W.deg (A.plus B) p.graph

private theorem cohRat_domain {W : Coh} [W.Strict] {A B : W.C.Ob} {p : W.G.Arr}
    (hr : CohRat W A B p) :
    let K := W.sat (A.plus B) p.graph
    let S := (A.plus B).sub K
    let pr1 := Arr.comp (A.fst B) ((A.plus B).incl K)
    let pr2 := Arr.comp (A.snd B) ((A.plus B).incl K)
    W.Bundle S ∧ Arr.On pr1 S A ∧ Arr.On pr2 S B ∧ pr1.Mono ∧ (W.η.arr pr1).Iso ∧
      W.d S = W.deg (A.plus B) p.graph ∧ Arr.comp p (W.η.arr pr1) = W.η.arr pr2 := by
  intro K S pr1 pr2
  have hK : K ≤ (A.plus B).full := reg_sat_le hr.graph
  have hinc : Arr.On ((A.plus B).incl K) S (A.plus B) := (A.plus B).incl_on K
  have ht_inc : (W.η.arr ((A.plus B).incl K)).tgt = (W.η.ob A).plus (W.η.ob B) :=
    (W.η.tgt_arr _).trans (by rw [hinc.tgt, ob_plusT W.η])
  have hp1 : Arr.On pr1 S A := ⟨by rw [Arr.src_comp, hinc.src], by rw [Arr.tgt_comp, tgt_fst]⟩
  have hp2 : Arr.On pr2 S B := ⟨by rw [Arr.src_comp, hinc.src], by rw [Arr.tgt_comp, tgt_snd]⟩
  have hsubB : W.Bundle S := by
    rw [W.bundle_iff]
    intro V hv he
    have hV : ((A.plus B).incl K).map V ≤ (A.plus B).full := by
      have hm := ((A.plus B).incl K).map_le_full V
      rwa [Ob.tgt_incl] at hm
    have hcut : W.η.cut (((A.plus B).incl K).map V) = ⊥ := by
      rw [cut_mapT W.η (by rw [Ob.src_incl (A.plus B) K]; exact hv), he, Arr.map_bot]
    have hbot : ((A.plus B).incl K).map V = ⊥ :=
      (W.bundle_iff (A.plus B)).mp hr.graph.bundle hV hcut
    exact le_bot_iff.mp (((arr_map_le_iff_le_comap ((A.plus B).incl K)
      (by rw [Ob.src_incl (A.plus B) K]; exact hv)).mp le_rfl).trans_eq
      (by rw [hbot, arr_comap_bot, (A.plus B).mono_incl K]))
  have hm_eta : (W.η.arr pr1).Mono := by
    refine le_bot_iff.mp fun x hx => ?_
    obtain ⟨hxm, hx0⟩ := Arr.mem_ker.mp hx
    rw [W.η.src_arr, hp1.src] at hxm
    have he1 : (W.η.arr ((A.plus B).incl K)).im = p.graph := by
      rw [← cut_imT W.η, Ob.im_incl hK, reg_eta_sat hr.graph]
    have hin : (W.η.arr ((A.plus B).incl K)) x ∈ p.graph :=
      he1 ▸ ((W.η.arr ((A.plus B).incl K)).apply_mem_im x)
    have hfst0 : (W.η.ob A).fst (W.η.ob B) ((W.η.arr ((A.plus B).incl K)) x) = 0 := by
      simpa only [pr1, arr_compT W.η (hinc.tgt.trans (src_fst A B).symm), Arr.comp_apply,
        arr_fstT W.η] using hx0
    have hpair_m : (W.η.arr ((A.plus B).incl K)) x ∈ ((W.η.ob A).plus (W.η.ob B)).full :=
      ht_inc ▸ (W.η.arr ((A.plus B).incl K)).apply_mem x
    have hzip := unzip (W.η.ob A) (W.η.ob B) hpair_m
    rw [← hzip, hfst0] at hin
    have hsnd0 : (W.η.ob A).snd (W.η.ob B) ((W.η.arr ((A.plus B).incl K)) x) = 0 := by
      have hzmg := zip_mem_graph (f := p) (x := 0)
        (y := (W.η.ob A).snd (W.η.ob B) ((W.η.arr ((A.plus B).incl K)) x))
        (hr.hom.tgt.symm ▸ ((W.η.ob A).snd (W.η.ob B)).apply_mem _)
      rw [hr.hom.src, hr.hom.tgt] at hzmg
      have hm := hzmg.mp hin
      rw [map_zero] at hm; exact hm.symm
    have hzz : zip (W.η.ob A) (W.η.ob B) 0 0 = 0 := by
      have hu := unzip (W.η.ob A) (W.η.ob B) ((W.η.ob A).plus (W.η.ob B)).full.zero_mem
      rwa [map_zero, map_zero] at hu
    have hinc0 : (W.η.arr ((A.plus B).incl K)) x = 0 := by
      rw [← hzip, hfst0, hsnd0, hzz]
    have hker_inc : (W.η.arr ((A.plus B).incl K)).ker = ⊥ := mono_arrT W.η ((A.plus B).mono_incl K)
    exact hker_inc ▸ Arr.mem_ker.mpr ⟨by rwa [W.η.src_arr, hinc.src], hinc0⟩
  have he_eta : (W.η.arr pr1).Epi := by
    have ht1 : (W.η.arr pr1).tgt = W.η.ob A := (W.η.tgt_arr pr1).trans (congrArg W.η.ob hp1.tgt)
    refine le_antisymm (ht1 ▸ (W.η.arr pr1).im_le_full) ?_
    intro a ha
    rw [ht1] at ha
    have hz_m : zip (W.η.ob A) (W.η.ob B) a (p a) ∈ p.graph := by
      have hzmg := zip_mem_graph (f := p) (x := a) (y := p a) (hr.hom.tgt.symm ▸ p.apply_mem a)
      rw [hr.hom.src, hr.hom.tgt] at hzmg
      exact hzmg.mpr rfl
    have he1 : (W.η.arr ((A.plus B).incl K)).im = p.graph := by
      rw [← cut_imT W.η, Ob.im_incl hK, reg_eta_sat hr.graph]
    obtain ⟨u, hu, heu⟩ := Arr.mem_im.mp (he1.symm ▸ hz_m)
    refine Arr.mem_im.mpr ⟨u, by rwa [W.η.src_arr, hp1.src, ← hinc.src, ← W.η.src_arr], ?_⟩
    rw [show pr1 = Arr.comp (A.fst B) ((A.plus B).incl K) from rfl,
        arr_compT W.η (hinc.tgt.trans (src_fst A B).symm), Arr.comp_apply, arr_fstT W.η, heu,
        fst_zip, Ob.id_apply ha]
  have hm1 : pr1.Mono := by
    refine (W.bundle_iff S).mp hsubB (hp1.src ▸ pr1.ker_le_full) ?_
    rw [cut_kerT W.η, hm_eta]
  have hd_eq : W.d S = W.deg (A.plus B) p.graph := by
    change W.d S = W.charge K
    rw [← Ob.im_incl hK, ← d_im W hinc.src ((A.plus B).mono_incl K)]
  have hcomm : Arr.comp p (W.η.arr pr1) = W.η.arr pr2 := by
    refine Arr.ext (by rw [Arr.src_comp, W.η.src_arr, hp1.src, W.η.src_arr, hp2.src])
      (by rw [Arr.tgt_comp, hr.hom.tgt, W.η.tgt_arr, hp2.tgt]) fun u => ?_
    have he1 : (W.η.arr ((A.plus B).incl K)).im = p.graph := by
      rw [← cut_imT W.η, Ob.im_incl hK, reg_eta_sat hr.graph]
    have hin : (W.η.arr ((A.plus B).incl K)) u ∈ p.graph :=
      he1 ▸ ((W.η.arr ((A.plus B).incl K)).apply_mem_im u)
    have hpair_m : (W.η.arr ((A.plus B).incl K)) u ∈ ((W.η.ob A).plus (W.η.ob B)).full :=
      ht_inc ▸ (W.η.arr ((A.plus B).incl K)).apply_mem u
    have hzip := unzip (W.η.ob A) (W.η.ob B) hpair_m
    rw [← hzip] at hin
    have hzmg := zip_mem_graph (f := p)
      (x := (W.η.ob A).fst (W.η.ob B) ((W.η.arr ((A.plus B).incl K)) u))
      (y := (W.η.ob A).snd (W.η.ob B) ((W.η.arr ((A.plus B).incl K)) u))
      (hr.hom.tgt.symm ▸ ((W.η.ob A).snd (W.η.ob B)).apply_mem _)
    rw [hr.hom.src, hr.hom.tgt] at hzmg
    have hm := hzmg.mp hin
    rw [Arr.comp_apply,
        show pr1 = Arr.comp (A.fst B) ((A.plus B).incl K) from rfl,
        show pr2 = Arr.comp (A.snd B) ((A.plus B).incl K) from rfl,
        arr_compT W.η (hinc.tgt.trans (src_fst A B).symm),
        arr_compT W.η (hinc.tgt.trans (src_snd A B).symm),
        Arr.comp_apply, Arr.comp_apply, arr_fstT W.η, arr_sndT W.η, hm]
  exact ⟨hsubB, hp1, hp2, hm1, ⟨hm_eta, he_eta⟩, hd_eq, hcomm⟩

private theorem cohPole_nonneg {W : Coh} [W.Strict] {A B : W.C.Ob} {p : W.G.Arr}
    (hr : CohRat W A B p) : 0 ≤ cohPole W A B p := by
  obtain ⟨hS, hp1, _, _, hiso, hd_eq, _⟩ := cohRat_domain hr
  have hle := isogeny_d_le ⟨hS, hr.left, hp1, hiso.1, hiso.2⟩
  rw [cohPole, ← hd_eq]; linarith

private theorem cohPole_le_iff {W : Coh} [W.Strict] {A B : W.C.Ob} {p : W.G.Arr}
    (hr : CohRat W A B p) : cohPole W A B p ≤ 0 ↔ W.Integral A B p := by
  obtain ⟨hS, hp1, hp2, hm1, hiso, hd_eq, hcomm⟩ := cohRat_domain hr
  constructor
  · intro hp0
    have hl : cohLoss W (Arr.comp (A.fst B) ((A.plus B).incl (W.sat (A.plus B) p.graph))) = 0 := by
      rw [cohLoss_of_mono W hp1 hr.left hm1, hiso.2, W.η.tgt_arr, hp1.tgt, deg_full, hd_eq]
      unfold cohPole at hp0
      have hnn := cohPole_nonneg hr
      unfold cohPole at hnn; linarith
    have he1 : (Arr.comp (A.fst B) ((A.plus B).incl (W.sat (A.plus B) p.graph))).Epi := by
      let pr1' := Arr.comp (A.fst B) ((A.plus B).incl (W.sat (A.plus B) p.graph))
      have hs : W.Saturated A pr1'.im := (cohLoss_eq_zero W hp1 hr.left).mp hl
      have him1 : (W.η.arr pr1').im = (W.η.ob A).full := by
        calc (W.η.arr pr1').im = (W.η.arr pr1').tgt.full := hiso.2
          _ = (W.η.ob A).full := by rw [W.η.tgt_arr, hp1.tgt]
      have hc1 : W.η.cut pr1'.im = (W.η.arr pr1').im := cut_imT W.η pr1'
      exact hp1.tgt ▸ saturated_eq_of_eta hs (saturated_full W A)
        (hc1.trans (him1.trans (cut_fullT W.η A).symm))
    have hp1_iso : (Arr.comp (A.fst B) ((A.plus B).incl (W.sat (A.plus B) p.graph))).Iso :=
      ⟨hm1, he1⟩
    let lift := Arr.comp (Arr.comp (A.snd B) ((A.plus B).incl (W.sat (A.plus B) p.graph)))
      (Arr.comp (A.fst B) ((A.plus B).incl (W.sat (A.plus B) p.graph))).inv
    refine ⟨hr.left, hr.right, hr.hom, lift,
      ⟨by rw [Arr.src_comp, Arr.src_inv, hp1.tgt], by rw [Arr.tgt_comp, hp2.tgt]⟩, ?_⟩
    have hcomp := congrArg (fun g => Arr.comp g (W.η.arr
      (Arr.comp (A.fst B) ((A.plus B).incl (W.sat (A.plus B) p.graph))).inv)) hcomm
    rw [Arr.comp_assoc, ← arr_compT W.η (by rw [Arr.tgt_inv, hp1.src]),
        iso_comp_inv hp1_iso, hp1.tgt, arr_idT W.η, Arr.comp_id hr.hom.src,
        ← arr_compT W.η (by rw [Arr.tgt_inv, hp1.src, hp2.src])] at hcomp
    exact hcomp.symm
  · rintro ⟨_, _, _, f, hf, rfl⟩
    have hp_on : Arr.On (f.src.id.pair f) A (A.plus B) :=
      ⟨(src_pair f.src.id f).trans ((Ob.src_id f.src).trans hf.src),
       (tgt_pair f.src.id f).trans (by rw [Ob.tgt_id, hf.src, hf.tgt])⟩
    have hgraph : (W.η.arr f).graph = W.η.cut (f.graph) := by
      rw [Arr.graph, Arr.graph, cut_imT W.η, arr_pairT W.η (Ob.src_id f.src), arr_idT W.η, W.η.src_arr]
    have hd_f : W.charge f.graph = W.d A := by
      have hsrc_p : (f.src.id.pair f).src = A := hp_on.src
      have hmono_p : (f.src.id.pair f).Mono := mono_pair_left f.src.mono_id (Ob.tgt_id f.src)
      rw [Arr.graph, d_im W hsrc_p hmono_p]
    have hdeg_ge : W.d A ≤ W.deg (A.plus B) (W.η.arr f).graph := by
      rw [← hd_f]
      exact charge_le_deg W (hp_on.tgt ▸ (f.src.id.pair f).im_le_full) hgraph.symm
    unfold cohPole; linarith

private theorem pole_le_loss_coh (W : Coh) [W.Strict] {A B D : W.C.Ob} {f g : W.C.Arr}
    {p : W.G.Arr} (hf : Arr.On f A B) (hg : Arr.On g A D)
    (hp : Arr.On p (W.η.ob B) (W.η.ob D))
    (hb : W.Bundle B) (hd : W.Bundle D)
    (epi : (W.η.arr f).Epi) (comm : Arr.comp p (W.η.arr f) = W.η.arr g) :
    CohRat W B D p ∧ cohPole W B D p ≤ cohLoss W f := by
  have eq : W.η.arr (Arr.pair f g) = Arr.comp (Arr.pair p.src.id p) (W.η.arr f) := by
    rw [arr_pairT W.η (hf.src.trans hg.src.symm), pair_comp (Ob.src_id p.src), comm,
        Arr.id_comp (by rw [W.η.tgt_arr, hf.tgt, ← hp.src])]
  have im : (W.η.arr (Arr.pair f g)).im = p.graph := by
    rw [eq, Arr.im_comp, epi_im_eq_tgt epi, W.η.tgt_arr, hf.tgt, ← hp.src]
    change (p.src.id.pair p).map (p.src.id.pair p).src.full = p.graph
    rw [Arr.map_full rfl]; rfl
  have htgt_fg : (Arr.pair f g).tgt = B.plus D :=
    (tgt_pair f g).trans (by rw [hf.tgt, hg.tgt])
  refine ⟨⟨hb, hd, hp, im ▸ bundle_reg_im (bundle_plus hb hd) htgt_fg⟩, ?_⟩
  have h := cohLoss_nonneg W (pair_on hf hg) (bundle_plus hb hd)
  have hker : (W.η.arr (Arr.pair f g)).ker = (W.η.arr f).ker := by
    rw [eq]
    have hm : (Arr.pair p.src.id p).Mono := mono_pair_left p.src.mono_id (Ob.tgt_id p.src)
    exact Arr.Mono.ker_comp hm (by rw [W.η.tgt_arr, hf.tgt, src_pair, Ob.src_id, hp.src])
  rw [cohLoss_eq W (pair_on hf hg), im, hker] at h
  rw [cohPole, cohLoss_of_eta_epi W hf epi]
  linarith

private theorem map_plus_graph_coh {C : Sheet} [C.Ab] {A B X Y : C.Ob} {f g u v : C.Arr}
    (hf : Arr.On f A B) (hg : Arr.On g X Y) (hu : Arr.On u A X) (hv : Arr.On v B Y)
    (epi : u.Epi) (comm : Arr.comp g u = Arr.comp v f) :
    (HasPlus.plus u v).map f.graph = g.graph := by
  have eq : Arr.comp (HasPlus.plus u v) (Arr.pair f.src.id f) =
      Arr.comp (Arr.pair g.src.id g) u := by
    rw [arr_plus_pair (Ob.src_id f.src) (hu.src.trans (hf.src.symm.trans (Ob.tgt_id f.src).symm))
          (hv.src.trans hf.tgt.symm),
        Arr.comp_id (hu.src.trans hf.src.symm), pair_comp (Ob.src_id g.src),
        Arr.id_comp (by rw [hu.tgt, hg.src]), comm]
  rw [Arr.graph, ← Arr.im_comp, eq, Arr.im_comp, epi_im_eq_tgt epi, hu.tgt, ← hg.src]
  change (g.src.id.pair g).map (g.src.id.pair g).src.full = g.graph
  rw [Arr.map_full rfl]; rfl

private theorem plus_comp_plus' {C : Sheet} {f g h k : C.Arr}
    (e1 : g.tgt = f.src) (e2 : k.tgt = h.src) :
    Arr.comp (HasPlus.plus f h) (HasPlus.plus g k) = HasPlus.plus (Arr.comp f g) (Arr.comp h k) :=
  Arr.ext (by rw [Arr.src_comp, src_arr_plus, src_arr_plus, Arr.src_comp, Arr.src_comp])
    (by rw [Arr.tgt_comp, tgt_arr_plus, tgt_arr_plus, Arr.tgt_comp, Arr.tgt_comp]) fun x => by
      rw [Arr.comp_apply, arr_plus_apply, arr_plus_apply, arr_plus_apply,
          Arr.src_comp, Arr.src_comp, Arr.tgt_comp, Arr.tgt_comp,
          e1, e2, fst_zip, snd_zip, Arr.comp_apply, Arr.comp_apply,
          Ob.id_apply (e1 ▸ g.apply_mem _), Ob.id_apply (e2 ▸ k.apply_mem _)]

private def radPlus {C : Sheet} (X Y : C.Radial) : C.Radial where
  obj w := (X.obj w).plus (Y.obj w)
  arr e := HasPlus.plus (X.arr e) (Y.arr e)

private theorem isFlow_plus {W : Coh} [W.Here] {Q : Set Nat.Primes} {X Y : W.C.Radial}
    (hx : IsFlow X Q) (hy : IsFlow Y Q) : IsFlow (radPlus X Y) Q := by
  refine {
    valid := fun e => arr_plus_on (hx.valid e) (hy.valid e)
    two := hx.two
    rad_self := fun hp u => by
      change HasPlus.plus (X.rad _ u u) (Y.rad _ u u) = ((X.obj u).plus (Y.obj u)).id
      rw [hx.rad_self hp, hy.rad_self hp, id_plus_id]
    rad_comp := fun hp u v w hu hv => by
      change Arr.comp (HasPlus.plus (X.rad _ v w) (Y.rad _ v w)) (HasPlus.plus (X.rad _ u v) (Y.rad _ u v)) =
        HasPlus.plus (X.rad _ u w) (Y.rad _ u w)
      rw [plus_comp_plus' ((hx.valid.rad _ u v).tgt.trans (hx.valid.rad _ v w).src.symm)
            ((hy.valid.rad _ u v).tgt.trans (hy.valid.rad _ v w).src.symm),
          hx.rad_comp hp hu hv, hy.rad_comp hp hu hv]
    rad_comm := fun hp hq u v v' w hu hu' he => by
      change Arr.comp (HasPlus.plus (X.rad _ v w) (Y.rad _ v w)) (HasPlus.plus (X.rad _ u v) (Y.rad _ u v)) =
        Arr.comp (HasPlus.plus (X.rad _ v' w) (Y.rad _ v' w)) (HasPlus.plus (X.rad _ u v') (Y.rad _ u v'))
      rw [plus_comp_plus' ((hx.valid.rad _ u v).tgt.trans (hx.valid.rad _ v w).src.symm)
            ((hy.valid.rad _ u v).tgt.trans (hy.valid.rad _ v w).src.symm),
          plus_comp_plus' ((hx.valid.rad _ u v').tgt.trans (hx.valid.rad _ v' w).src.symm)
            ((hy.valid.rad _ u v').tgt.trans (hy.valid.rad _ v' w).src.symm),
          hx.rad_comm hp hq hu hu' he, hy.rad_comm hp hq hu hu' he]
    isSharp := fun {p} hp {u v} hu => by
      obtain ⟨l1, h1, s1⟩ := hx.isSharp hp hu
      obtain ⟨l2, h2, s2⟩ := hy.isSharp hp hu
      let pl := W.place (some p)
      let lo := min l1 l2
      let hi := max h1 h2
      have hmap_pow : ∀ {d : ℝ} {X' Y' : W.C.Ob} {f : W.C.Arr}, Arr.On f X' Y' →
          f.map (pl.power d X') ≤ pl.power d Y' := fun {d _ _ f} hf => by
        rw [Coh.Place.power, ← Arr.im_comp, ← incoming_nat pl hf]
        exact Arr.im_comp_le_im _ _
      have hpow_mem : ∀ {d : ℝ} {A B : W.C.Ob} {z : W.C.El}, z ∈ (A.plus B).full →
          (z ∈ pl.power d (A.plus B) ↔ A.fst B z ∈ pl.power d A ∧ A.snd B z ∈ pl.power d B) := by
        intro d A B z hz
        constructor
        · intro hpz
          exact ⟨hmap_pow ⟨src_fst A B, tgt_fst A B⟩ (Arr.mem_map_of_mem _ hpz),
                 hmap_pow ⟨src_snd A B, tgt_snd A B⟩ (Arr.mem_map_of_mem _ hpz)⟩
        · rintro ⟨ha, hb⟩
          have heq : z = A.inl B (A.fst B z) + A.inr B (A.snd B z) := by
            have := congrArg (fun a : W.C.Arr => a z) (inl_fst_add_inr_snd A B)
            have hpar : (Arr.comp (A.inl B) (A.fst B)).Par (Arr.comp (A.inr B) (A.snd B)) :=
              ⟨by rw [Arr.src_comp, Arr.src_comp, src_fst, src_snd],
               by rw [Arr.tgt_comp, Arr.tgt_comp, tgt_inl, tgt_inr]⟩
            rw [Arr.add_apply hpar, Arr.comp_apply, Arr.comp_apply, Ob.id_apply hz] at this
            exact this.symm
          rw [heq]
          exact (pl.power d (A.plus B)).add_mem
            (hmap_pow ⟨src_inl A B, tgt_inl A B⟩ (Arr.mem_map_of_mem _ ha))
            (hmap_pow ⟨src_inr A B, tgt_inr A B⟩ (Arr.mem_map_of_mem _ hb))
      have him_plus : ∀ {A B C D : W.C.Ob} {f g : W.C.Arr} (hf : Arr.On f A B) (hg : Arr.On g C D)
          {z : W.C.El}, z ∈ (B.plus D).full →
            (z ∈ (HasPlus.plus f g).im ↔ B.fst D z ∈ f.im ∧ B.snd D z ∈ g.im) := by
        intro A B C D f g hf hg z hzb
        constructor
        · intro hz
          obtain ⟨u, _, rfl⟩ := Arr.mem_im.mp hz
          rw [arr_plus_apply, hf.src, hg.src, hf.tgt, hg.tgt, fst_zip, snd_zip,
              Ob.id_apply (by rw [← hf.tgt]; exact f.apply_mem _),
              Ob.id_apply (by rw [← hg.tgt]; exact g.apply_mem _)]
          exact ⟨f.apply_mem_im _, g.apply_mem_im _⟩
        · rintro ⟨⟨a, _, hae⟩, ⟨b, _, hbe⟩⟩
          refine Arr.mem_im.mpr ⟨zip A C a b, by rw [src_arr_plus, hf.src, hg.src]; exact zip_mem A C a b, ?_⟩
          rw [arr_plus_apply, hf.src, hg.src, hf.tgt, hg.tgt, fst_zip, snd_zip,
              Arr.apply_id hf.src, Arr.apply_id hg.src, hae, hbe]
          exact unzip B D hzb
      refine ⟨lo, hi, ⟨⟨bundle_plus s1.source s2.source, bundle_plus s1.target s2.target,
        arr_plus_on s1.on s2.on,
        ⟨by change (W.η.arr (HasPlus.plus (X.rad p u v) (Y.rad p u v))).Mono
            rw [arr_plusT W.η]
            refine le_bot_iff.mp fun z hz => ?_
            obtain ⟨hzm, hz0⟩ := Arr.mem_ker.mp hz
            rw [src_arr_plus] at hzm
            rw [arr_plus_apply] at hz0
            have h10 : (W.η.arr (X.rad p u v)) ((W.η.arr (X.rad p u v)).src.fst (W.η.arr (Y.rad p u v)).src z) = 0 := by
              have hfx := congrArg ((W.η.arr (X.rad p u v)).tgt.fst (W.η.arr (Y.rad p u v)).tgt) hz0
              rw [fst_zip, map_zero, Ob.id_apply ((W.η.arr (X.rad p u v)).apply_mem _)] at hfx
              exact hfx
            have h20 : (W.η.arr (Y.rad p u v)) ((W.η.arr (X.rad p u v)).src.snd (W.η.arr (Y.rad p u v)).src z) = 0 := by
              have hfx := congrArg ((W.η.arr (X.rad p u v)).tgt.snd (W.η.arr (Y.rad p u v)).tgt) hz0
              rw [snd_zip, map_zero, Ob.id_apply ((W.η.arr (Y.rad p u v)).apply_mem _)] at hfx
              exact hfx
            have hf0 := mem_cut_bot.mp (s1.generic.1 ▸ Arr.mem_ker.mpr ⟨((W.η.arr (X.rad p u v)).src.fst _).apply_mem z, h10⟩)
            have hg0 := mem_cut_bot.mp (s2.generic.1 ▸ Arr.mem_ker.mpr ⟨((W.η.arr (X.rad p u v)).src.snd _).apply_mem z, h20⟩)
            have hz_eq := unzip (W.η.arr (X.rad p u v)).src (W.η.arr (Y.rad p u v)).src hzm
            have hzz : zip (W.η.arr (X.rad p u v)).src (W.η.arr (Y.rad p u v)).src 0 0 = 0 := by
              have h0 := unzip (W.η.arr (X.rad p u v)).src (W.η.arr (Y.rad p u v)).src
                ((W.η.arr (X.rad p u v)).src.plus (W.η.arr (Y.rad p u v)).src).full.zero_mem
              rwa [map_zero, map_zero] at h0
            exact mem_cut_bot.mpr (by rw [← hz_eq, hf0, hg0, hzz]),
         by change (W.η.arr (HasPlus.plus (X.rad p u v) (Y.rad p u v))).Epi
            rw [arr_plusT W.η]
            refine le_antisymm (Arr.im_le_full _) fun z hz => ?_
            rw [tgt_arr_plus] at hz
            obtain ⟨a, ha, hae⟩ := Arr.mem_im.mp (s1.generic.2.symm ▸ ((W.η.arr (X.rad p u v)).tgt.fst _).apply_mem z)
            obtain ⟨b, hb, hbe⟩ := Arr.mem_im.mp (s2.generic.2.symm ▸ ((W.η.arr (X.rad p u v)).tgt.snd _).apply_mem z)
            refine Arr.mem_im.mpr ⟨zip (W.η.arr (X.rad p u v)).src (W.η.arr (Y.rad p u v)).src a b,
              by rw [src_arr_plus]; exact zip_mem _ _ a b, ?_⟩
            rw [arr_plus_apply, fst_zip, snd_zip, Arr.apply_id rfl, Arr.apply_id rfl, hae, hbe]
            exact unzip _ _ hz⟩⟩,
        le_min s1.nonneg s2.nonneg,
        (min_le_left _ _).trans (s1.le.trans (le_max_left _ _)), ?_, ?_⟩⟩
      · intro z hz
        have hzm : z ∈ ((X.obj v).plus (Y.obj v)).full :=
          ((arr_plus_on s1.on s2.on).tgt ▸ (HasPlus.plus (X.rad p u v) (Y.rad p u v)).im_le_full) hz
        obtain ⟨h1', h2'⟩ := (him_plus s1.on s2.on hzm).mp hz
        exact (hpow_mem hzm).mpr
          ⟨power_anti pl (le_min s1.nonneg s2.nonneg) (min_le_left _ _) _ (s1.lower h1'),
           power_anti pl (le_min s1.nonneg s2.nonneg) (min_le_right _ _) _ (s2.lower h2')⟩
      · intro z hz
        have hzm : z ∈ ((X.obj v).plus (Y.obj v)).full := (power_le_full pl hi _) hz
        obtain ⟨h1', h2'⟩ := (hpow_mem hzm).mp hz
        exact (him_plus s1.on s2.on hzm).mpr
          ⟨s1.upper (power_anti pl s1.hi_nonneg (le_max_left _ _) _ h1'),
           s2.upper (power_anti pl s2.hi_nonneg (le_max_right _ _) _ h2')⟩
  }

private theorem integral_of_eval_coh [SlotTheory] {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.IsRF P) {Y : W.C.Radial} (hy : IsFlow Y P) {B : Box} {f : ℝ → W.G.Arr}
    (hf : (W.η.table (F.slot B)).IsHom (W.η.table Y) f)
    (ev : ∀ᶠ w in atTop, W.Integral (F.T w) (Y.obj w) (Arr.comp (f w) (W.η.arr (F.eval B w))))
    (u : ℝ) : W.Integral (F.S B u) (Y.obj u) (f u) := by
  have hflowB : IsFlow (F.slot B) P := (sharpRF_flowsIn h.toSharpRF B).toIsFlow
  have hplus : IsFlow (radPlus (F.slot B) Y) P := isFlow_plus hflowB hy
  have hev_epi : ∀ᶠ w in atTop, (W.η.arr (F.eval B w)).Epi :=
    Filter.eventually_atTop.mpr ⟨B.mass, fun w hw => (SlotTheory.maxEval h.toWeakRF).eval_epi hw⟩
  have hev_loss : Tendsto (fun w => cohLoss W (F.eval B w)) atTop (𝓝 0) :=
    (h.full B).congr' (hev_epi.mono fun _ e => baseRF_defect_eq_loss h.toBaseRF e)
  have hmap_graph : ∀ {q : Nat.Primes}, q ∈ P → ∀ {a b : ℝ}, a ≤ b →
      (W.η.arr ((radPlus (F.slot B) Y).rad q a b)).map (f a).graph = (f b).graph :=
    fun {q} hq {a b} hab => by
      change (W.η.arr (HasPlus.plus ((F.slot B).rad q a b) (Y.rad q a b))).map (f a).graph = (f b).graph
      rw [arr_plusT W.η]
      exact map_plus_graph_coh (hf.on a) (hf.on b)
        ⟨(W.η.src_arr _).trans (congrArg W.η.ob (hflowB.valid.rad q a b).src),
         (W.η.tgt_arr _).trans (congrArg W.η.ob (hflowB.valid.rad q a b).tgt)⟩
        ⟨(W.η.src_arr _).trans (congrArg W.η.ob (hy.valid.rad q a b).src),
         (W.η.tgt_arr _).trans (congrArg W.η.ob (hy.valid.rad q a b).tgt)⟩
        (isFlow_isogeny hflowB hq hab).generic.2 (hf.rad q a b)
  have hle : ∀ᶠ w in atTop, CohRat W (F.S B w) (Y.obj w) (f w) ∧
      cohPole W (F.S B w) (Y.obj w) (f w) ≤ cohLoss W (F.eval B w) := by
    filter_upwards [hev_epi, ev] with w e i
    exact pole_le_loss_coh W (h.valid.eval B w) (lift_on W _ _ _) (hf.on w)
      (h.bundle_S B w) (isFlow_bundle hy w) e (integral_eta_lift i).symm
  obtain ⟨r0, hrat0, _⟩ := hle.exists
  have hrat : ∀ v : ℝ, CohRat W (F.S B v) (Y.obj v) (f v) := fun v => by
    refine ⟨h.bundle_S B v, isFlow_bundle hy v, hf.on v, ?_⟩
    obtain ⟨q, hq⟩ := P.exists_mem
    rcases le_total r0 v with rv | vr
    · rw [← hmap_graph hq rv]
      exact reg_map hrat0.graph (isFlow_bundle hplus v) (hplus.valid.rad q r0 v)
    · have hi := isFlow_isogeny hplus hq vr
      have hr := reg_comap hrat0.graph (isFlow_bundle hplus v) hi.on
      rwa [← hmap_graph hq vr, Arr.Mono.comap_map hi.generic.1
        (by rw [W.η.src_arr, hi.on.src]
            change (f v).graph ≤ (W.η.ob (((F.slot B).obj v).plus (Y.obj v))).full
            rw [ob_plusT W.η]
            exact (hf.on v).graph_le_full)] at hr
  have hst : Stable (radPlus (F.slot B) Y) P (fun w => (f w).graph) :=
    ⟨fun w => (hrat w).graph, fun hq => hmap_graph hq⟩
  have hpole_const : ∀ v : ℝ, cohPole W (F.S B r0) (Y.obj r0) (f r0) = cohPole W (F.S B v) (Y.obj v) (f v) := by
    have hrate := (isFlow_hasRate hflowB).sub (isFlow_hasRate_deg hplus hst)
    have hnn : ∀ w, 0 ≤ cohPole W (F.S B w) (Y.obj w) (f w) := fun w => cohPole_nonneg (hrat w)
    intro v
    have hc := (HasRate.const 0).eq_of_le hrate hnn
    have := hrate r0 v
    rw [← hc, zero_mul] at this
    change cohPole W (F.S B v) (Y.obj v) (f v) - cohPole W (F.S B r0) (Y.obj r0) (f r0) = 0 at this
    linarith
  have hp0 : cohPole W (F.S B u) (Y.obj u) (f u) ≤ 0 :=
    ge_of_tendsto hev_loss (hle.mono fun w hw =>
      ((hpole_const u).symm.trans (hpole_const w)).le.trans hw.2)
  exact (cohPole_le_iff (hrat u)).mp hp0

/-! ### Blind cuts, tomography, and integral endomorphisms (ST/Coset/Form) -/

variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} (F : PhaseRF W P G)

structure Blind (w : ℝ) (m : Set (Z G)) (x : W.G.Cut) : Prop where
  clear : Clear W (F.fam.T w) x
  le (B : Box) : x ≤ F.ker w (B.profile.piece m)
  eq : ∃ B : Box, F.ker w (B.profile.piece m) = x

def Tomography (m : Set (Z G)) (w : ℝ) : Prop :=
  ∃ x y, Blind F w m x ∧ Blind F w mᶜ y ∧ Disjoint x y ∧
    x ⊔ y = (W.η.ob (F.fam.T w)).full

def Integral (m : Set (Z G)) : Prop :=
  ∃ f, F.fam.IsHom F.fam f ∧ ∀ B w, W.η.arr (f (.slot B w)) = F.proj B w m

variable {F} [KernelTheory] (h : F.Valid) {m : Set (Z G)}
include h

private theorem blind_rad {u v : ℝ} {x y : W.G.Cut}
    (hx : Blind F u m x) (hy : Blind F v m y) {q} (hq : q ∈ P) (hu : u ≤ v) :
    (W.η.arr (F.fam.tape.rad q u v)).map x ≤ y := by
  have hk := KernelTheory.law h
  obtain ⟨B, hb⟩ := hy.eq
  refine (Arr.map_mono _ (hx.le B)).trans ?_
  rw [← hb, ← hk.comap_ker_rad hq hu, Arr.map_comap]
  exact inf_le_right

private theorem blind_eval {w} {x} (hx : Blind F w m x) (hm : MeasurableSet m) (B : Box) :
    (W.η.arr (F.fam.eval B w)).map x ≤ (F.proj B w m).ker := by
  have hk := KernelTheory.law h
  refine (Arr.map_mono _ (hx.le B)).trans ?_
  rw [hk.ker_of_le_box (profile_piece_le B.profile), hk.slotKer_proj B w hm, Arr.map_comap]
  exact inf_le_right

omit h [KernelTheory] in
private theorem tomography_projection {w} (hw : Tomography F m w) :
    ∃ p : W.G.Arr, Arr.On p (W.η.ob (F.fam.T w)) (W.η.ob (F.fam.T w)) ∧
      Arr.comp p p = p ∧ W.Integral (F.fam.T w) (F.fam.T w) p ∧
      Blind F w m p.ker ∧ Blind F w mᶜ p.im := by
  obtain ⟨x, y, hx, hy, d, s⟩ := hw
  rw [sup_comm] at s
  obtain ⟨p, hon, hidem, rfl, rfl, hi⟩ := clear_projection hy.clear hx.clear d.symm s
  exact ⟨p, hon, hidem, hi, hx, hy⟩

omit h [KernelTheory] [W.Here] in
private theorem proj_intertwine_iff {C : Sheet} [C.Ab] {X Y : C.Ob} {p q f : C.Arr}
    (hp : IsProj p X) (hq : IsProj q Y) (hf : Arr.On f X Y) :
    Arr.comp f p = Arr.comp q f ↔ f.map p.im ≤ q.im ∧ f.map p.ker ≤ q.ker := by
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · rw [← Arr.im_comp, he]
      exact Arr.im_comp_le_im q f
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp hy
      obtain ⟨hxm, hx0⟩ := Arr.mem_ker.mp hx
      refine Arr.mem_ker.mpr ⟨by rw [hq.on.src, ← hf.tgt]; exact f.apply_mem x, ?_⟩
      have := congrArg (fun a : C.Arr => a x) he
      rw [Arr.comp_apply, Arr.comp_apply, hx0, map_zero] at this
      exact this.symm
  · rintro ⟨him, hker⟩
    refine Arr.ext (by rw [Arr.src_comp, Arr.src_comp, hp.on.src, hf.src])
      (by rw [Arr.tgt_comp, Arr.tgt_comp, hf.tgt, hq.on.tgt]) fun x => ?_
    have hsplit : X.id x = p x + rest p x := by
      rw [isProj_rest_apply hp.on, add_sub_cancel]
    have hfx : f (X.id x) = f (p x) + f (rest p x) := by rw [← map_add, ← hsplit]
    have h1 : q (f (p x)) = f (p x) :=
      (isProj_mem_im hq).mp (him (Arr.mem_map_of_mem f (p.apply_mem_im x)))
    have hker_r : (rest p).im = p.ker := by
      rw [← isProj_ker_rest (isProj_rest hp), isProj_rest_rest hp.on]
    have h2 : q (f (rest p x)) = 0 :=
      (Arr.mem_ker.mp (hker (Arr.mem_map_of_mem f (hker_r ▸ (rest p).apply_mem_im x)))).2
    have h3 : q (f (p x)) = q (f x) := by
      calc q (f (p x)) = q (f (p x) + f (rest p x)) := by rw [map_add, h2, add_zero]
        _ = q (f (X.id x)) := by rw [← hfx]
        _ = q (f x) := by rw [Arr.apply_id hf.src]
    rw [Arr.comp_apply, Arr.comp_apply]
    exact h1.symm.trans h3

theorem integral_of_tomography [SlotTheory] (full : F.fam.IsRF P) (hm : MeasurableSet m)
    (tm : ∀ w, Tomography F m w) : Integral F m := by
  choose p hp_on hp_idem hi hx hy using fun w => tomography_projection (tm w)
  have hp_proj : ∀ w, IsProj (p w) (W.η.ob (F.fam.T w)) := fun w => ⟨hp_on w, hp_idem w⟩
  let f : SlotV → W.G.Arr
    | .tape w => p w
    | .slot B w => F.proj B w m
  have ha : (W.η.table F.fam).IsHom (W.η.table F.fam) f := by
    apply Table.isHom_rf
    · refine Table.isHom_radial (fun w => hp_on w) ?_
      intro q u v
      symm
      have hon : Arr.On (W.η.arr (F.fam.tape.rad q u v)) (W.η.ob (F.fam.T u)) (W.η.ob (F.fam.T v)) :=
        ⟨by rw [W.η.src_arr, (full.valid.tape.rad q u v).src],
         by rw [W.η.tgt_arr, (full.valid.tape.rad q u v).tgt]⟩
      refine (proj_intertwine_iff (hp_proj u) (hp_proj v) hon).mpr ?_
      by_cases hv : q ∈ P ∧ u ≤ v
      · exact ⟨blind_rad h (hy u) (hy v) hv.1 hv.2, blind_rad h (hx u) (hx v) hv.1 hv.2⟩
      · rw [full.tape_laws.rad_zero hv, arr_zeroT W.η]
        exact ⟨le_trans (fun y hy' => by
            obtain ⟨z, _, rfl⟩ := Arr.mem_map.mp hy'
            rw [Ob.zero_apply]; exact mem_cut_bot.mpr rfl) bot_le,
          le_trans (fun y hy' => by
            obtain ⟨z, _, rfl⟩ := Arr.mem_map.mp hy'
            rw [Ob.zero_apply]; exact mem_cut_bot.mpr rfl) bot_le⟩
    · intro B
      exact Table.isHom_radial (fun _ => F.proj_on B _ m) (fun q u v => h.proj_rad B q u v hm)
    · intro B w
      have a : IsProj (F.proj B w m) (W.η.ob (F.fam.S B w)) :=
        ⟨F.proj_on B w m, by rw [← h.proj_inter B w hm hm, Set.inter_self]⟩
      symm
      have hev_on : Arr.On (W.η.arr (full.valid.eval B w |> fun _ => F.fam.eval B w))
          (W.η.ob (F.fam.T w)) (W.η.ob (F.fam.S B w)) :=
        ⟨by rw [W.η.src_arr, (full.valid.eval B w).src],
         by rw [W.η.tgt_arr, (full.valid.eval B w).tgt]⟩
      refine (proj_intertwine_iff (hp_proj w) a hev_on).mpr ?_
      refine ⟨?_, blind_eval h (hx w) hm B⟩
      have e : F.proj B w mᶜ = rest (F.proj B w m) := by
        rw [h.proj_compl B w hm, rest, a.on.src]
      rw [← isProj_ker_rest a, ← e]
      exact blind_eval h (hy w) hm.compl B
    · exact fun B A w => h.proj_res B A w hm
  have hint : ∀ v : SlotV, W.Integral (F.fam.obj v) (F.fam.obj v) (f v) := fun v => by
    cases v with
    | tape w => exact hi w
    | slot B w =>
      refine integral_of_eval_coh full (sharpRF_flowsIn full.toSharpRF B).toIsFlow (ha.slot B)
        (.of_forall fun u => ?_) w
      have sq := ha.eval B u
      have hev_on : Arr.On (W.η.arr (F.fam.eval B u)) (W.η.ob (F.fam.T u)) (W.η.ob (F.fam.S B u)) :=
        ⟨by rw [W.η.src_arr, (full.valid.eval B u).src],
         by rw [W.η.tgt_arr, (full.valid.eval B u).tgt]⟩
      rw [show Arr.comp (f (.slot B u)) (W.η.arr (F.fam.eval B u)) =
            Arr.comp (W.η.arr (F.fam.eval B u)) (f (.tape u)) from sq]
      have hfu := hi u
      refine ⟨full.bundle_T u, full.bundle_S B u,
        ⟨by rw [Arr.src_comp, hfu.on.src], by rw [Arr.tgt_comp, hev_on.tgt]⟩,
        Arr.comp (F.fam.eval B u) (W.lift (F.fam.T u) (F.fam.T u) (f (.tape u))),
        ⟨by rw [Arr.src_comp, (lift_on W _ _ _).src], by rw [Arr.tgt_comp, (full.valid.eval B u).tgt]⟩,
        by rw [arr_compT W.η ((lift_on W _ _ _).tgt.trans (full.valid.eval B u).src.symm),
               integral_eta_lift hfu]⟩
  let g : SlotV → W.C.Arr := fun v => W.lift (F.fam.obj v) (F.fam.obj v) (f v)
  have hg : F.fam.IsHom F.fam g :=
    ⟨fun v => lift_on W _ _ _, fun e => by
      have hrt : W.Bundle (F.fam.obj e.tgt) := (hint e.tgt).right
      apply bundle_ext hrt ((lift_on W _ _ _).comp (full.valid e))
        ((full.valid e).comp (lift_on W _ _ _))
      rw [arr_compT W.η ((full.valid e).tgt.trans (lift_on W _ _ _).src.symm),
          arr_compT W.η ((lift_on W _ _ _).tgt.trans (full.valid e).src.symm),
          integral_eta_lift (hint e.tgt), integral_eta_lift (hint e.src)]
      exact ha.comm e⟩
  exact ⟨g, hg, fun B w => integral_eta_lift (hint (.slot B w))⟩

theorem tomography_nonpos {w} (hw : w ≤ 0) : Tomography F m w := by
  have hk := KernelTheory.law h
  have r := h.rf
  have he : (W.η.ob (F.fam.T w)).full = ⊥ :=
    (tor_iff W (F.fam.T w)).mp (by rw [Coh.Tor, r.tape.rank, max_eq_right hw, mul_zero])
  have hb : ∀ n, Blind F w n ⊥ := fun n =>
    ⟨neutral_clear_bot (r.tape.neutral w), fun _ => bot_le, default,
     eq_bot_iff.mpr ((hk.host_ker w _).le.trans he.le)⟩
  exact ⟨⊥, ⊥, hb m, hb mᶜ, disjoint_bot_left, by rw [he, sup_idem]⟩

/-! ### Integral projectors from excess (ST/Coset/Reconstruct) -/

omit h [KernelTheory] [W.Here] in
private lemma frame_exists {w : ℝ} (hw : 0 < w) : ∃ B : Box, B.mass = w :=
  let I : Band := default
  ⟨⟨I, w / I.ell, (div_pos hw I.ell_pos).le⟩, div_mul_cancel₀ _ I.ell_pos.ne'⟩

section Lat
variable {L : Type*} [ValLat L] [OrderBot L]
  {w ρ : ℝ} {i : Intensity G} {K : Profile G → L} (laws : TapeLaws w ρ i K)
  {m : Set (Z G)} (hm : MeasurableSet m) {B : Box} (hB : B.mass = w)
include laws hm

omit h [KernelTheory] [W.Here] in
private lemma blind_lat (eq : ∀ (D : Box), D.mass = w →
      K (B.profile.piece m) = K (D.profile.piece m))
    (E : Box) : K (B.profile.piece m) ≤ K (E.profile.piece m) := by
  refine profile_of_clip _ laws.width_pos (C := fun P => K (B.profile.piece m) ≤ K P)
    (laws.le_total _) ?_ ?_
  · intro P Q h k
    rw [laws.sup]
    exact le_inf h k
  intro A hA
  let D : Box := ⟨A.band, w / A.ell, (div_pos laws.width_pos A.ell_pos).le⟩
  have sub : A ≤ D := ⟨le_rfl, (le_div_iff₀ A.ell_pos).mpr hA.le⟩
  rw [eq D (div_mul_cancel₀ _ A.ell_pos.ne')]
  apply laws.anti
  intro z
  rw [Profile.inf_apply, Profile.piece_apply _ hm, Profile.piece_apply _ hm]
  by_cases hz : z ∈ m
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    exact le_trans inf_le_right (Box.profile_mono sub z)
  · simp [hz]

include hB
variable [Strict L]

omit h [KernelTheory] [W.Here] in
private lemma pair_lat :
    Disjoint (K (B.profile.piece m)) (K (B.profile.piece mᶜ)) ∧
    K (B.profile.piece m) ⊔ K (B.profile.piece mᶜ) = K 0 := by
  have d : Disjoint (K (B.profile.piece m)) (K (B.profile.piece mᶜ)) := by
    have e : B.profile.piece m ⊔ B.profile.piece mᶜ = B.profile := by
      apply Profile.ext; intro z
      rw [Profile.sup_apply, Profile.piece_apply _ hm, Profile.piece_apply _ hm.compl]
      by_cases hz : z ∈ m
      · rw [indicator_of_mem hz, indicator_of_notMem (by simp [hz]), max_eq_left (B.profile.nonneg z)]
      · rw [indicator_of_notMem hz, indicator_of_mem (by simp [hz]), max_eq_right (B.profile.nonneg z)]
    rw [disjoint_iff, ← laws.sup, e]
    symm
    apply eq_of_len_eq bot_le
    rw [laws.bot, laws.frame hB le_rfl, intensity_m_profile, hB, sub_self, mul_zero]
  refine ⟨d, eq_of_len_eq (sup_le (laws.le_total _) (laws.le_total _)) ?_⟩
  have v := len_val (K (B.profile.piece m)) (K (B.profile.piece mᶜ))
  have a := mass_two i measurable_id B.profile hm
  rw [intensity_m_profile, hB, preimage_id, preimage_id] at a
  rw [d.eq_bot, laws.bot, zero_add, laws.frame hB (profile_piece_le B.profile),
    laws.frame hB (profile_piece_le B.profile), ← mul_add] at v
  rw [laws.total i.m_zero]
  have ha' : ρ * (i.m (B.profile.piece m) + i.m (B.profile.piece mᶜ)) = ρ * w := congrArg (ρ * ·) a
  linarith [v, ha']

end Lat

omit h in
private lemma clear_approx (h : F.Valid) (w) (Q : Profile G)
    (approx : ∀ {ε : ℝ}, 0 < ε → ∃ R,
      dist (F.ker w Q) (F.ker w R) < ε ∧ F.h w R ≤ ε) :
    Clear W (F.fam.T w) (F.ker w Q) := by
  have hk := KernelTheory.law h
  have cheap : F.h w Q ≤ 0 := by
    by_contra! ht
    obtain ⟨a, ha, lt⟩ := EReal.exists_between_coe_real ht
    have lsc := hk.cutCost_lsc (h.rf.bundle_T w)
    obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.mp (lsc (F.ker w Q) _ lt)
    obtain ⟨R, d, c⟩ := approx (lt_min hε (EReal.coe_pos.mp ha))
    have : (a : EReal) < F.h w R :=
      near ((dist_comm ..).trans_lt (lt_of_lt_of_le d (min_le_left ..)))
    exact this.not_ge (c.trans (EReal.coe_le_coe (min_le_right ..)))
  have reg := F.h_ne_top.mp ((cheap.trans_lt (by simp)).ne)
  rw [hk.h_eq reg, ← EReal.coe_zero, EReal.coe_le_coe_iff,
    div_le_iff₀ h.ρ_pos, zero_mul, neg_nonpos] at cheap
  exact clear_of_nonneg reg (h.rf.tape.neutral w) cheap

/-! ### Joint coset splitting and crossings (ST/Coset/Transport) -/

omit h [KernelTheory] in
private lemma integral_loc_cross [LocalTheory] {m : Set (Z G)} (hm : MeasurableSet m)
    (i : Integral F m) (h : F.Valid)
    {p} (hp : p ∈ P) {d} (hd : 0 ≤ d) {B A} (hc : Box.Cross p d B A) (w : ℝ) :
    Arr.comp (F.loc p d A w m) (F.fam.cross p d B A w) =
      Arr.comp (F.fam.cross p d B A w) (F.loc p d B w m) := by
  obtain ⟨f, hf, e⟩ := i
  have hl : ∀ C u, F.loc p d C u m = (W.place (some p)).redArr d (f (.slot C u)) := fun C u => by
    have b := h.rf.bundle_S C u
    have sp1 := specializes_arr (W.extended (some p)) hd b b (hf.on (.slot C u))
    rw [e C u] at sp1
    exact spec_unique (specializable_spec (h.specializable hp hd C u hm)) sp1
  have hc_ok := weakRF_isCross h.rf hp hd hc
  obtain ⟨q, hq, hne⟩ := P.exists_mem_ne p
  have htail : ∀ᶠ u in atTop,
      Arr.comp (F.loc p d A u m) (F.fam.cross p d B A u) =
      Arr.comp (F.fam.cross p d B A u) (F.loc p d B u m) := by
    filter_upwards [periodRF_eventually_epi_red_eval h.rf.toPeriodRF hp B hd] with u hepi
    rw [hl A u, hl B u]
    have hmidA : (F.fam.eval A u).tgt = (f (.slot A u)).src :=
      (h.rf.valid.eval A u).tgt.trans (hf.on (.slot A u)).src.symm
    have hmidT : (f (.tape u)).tgt = (F.fam.eval A u).src :=
      (hf.on (.tape u)).tgt.trans (h.rf.valid.eval A u).src.symm
    have he1 : Arr.comp (Arr.comp ((W.place (some p)).redArr d (f (.slot A u))) (F.fam.cross p d B A u))
        ((W.place (some p)).redArr d (F.fam.eval B u)) =
        Arr.comp (Arr.comp (F.fam.cross p d B A u) ((W.place (some p)).redArr d (f (.slot B u))))
          ((W.place (some p)).redArr d (F.fam.eval B u)) := by
      calc
        Arr.comp (Arr.comp ((W.place (some p)).redArr d (f (.slot A u))) (F.fam.cross p d B A u))
            ((W.place (some p)).redArr d (F.fam.eval B u))
            = Arr.comp ((W.place (some p)).redArr d (f (.slot A u)))
                (Arr.comp (F.fam.cross p d B A u) ((W.place (some p)).redArr d (F.fam.eval B u))) :=
                Arr.comp_assoc _ _ _
        _ = Arr.comp ((W.place (some p)).redArr d (f (.slot A u)))
              ((W.place (some p)).redArr d (F.fam.eval A u)) := by rw [hc_ok.eval u]
        _ = (W.place (some p)).redArr d (Arr.comp (f (.slot A u)) (F.fam.eval A u)) :=
              (redArr_comp _ d hmidA).symm
        _ = (W.place (some p)).redArr d (Arr.comp (F.fam.eval A u) (f (.tape u))) := by rw [hf.eval A u]
        _ = Arr.comp ((W.place (some p)).redArr d (F.fam.eval A u))
              ((W.place (some p)).redArr d (f (.tape u))) := redArr_comp _ d hmidT
        _ = Arr.comp (Arr.comp (F.fam.cross p d B A u) ((W.place (some p)).redArr d (F.fam.eval B u)))
              ((W.place (some p)).redArr d (f (.tape u))) := by rw [hc_ok.eval u]
        _ = Arr.comp (F.fam.cross p d B A u)
              (Arr.comp ((W.place (some p)).redArr d (F.fam.eval B u))
                ((W.place (some p)).redArr d (f (.tape u)))) := Arr.comp_assoc _ _ _
        _ = Arr.comp (F.fam.cross p d B A u)
              ((W.place (some p)).redArr d (Arr.comp (F.fam.eval B u) (f (.tape u)))) := by
              rw [← redArr_comp _ d ((hf.on (.tape u)).tgt.trans (h.rf.valid.eval B u).src.symm)]
        _ = Arr.comp (F.fam.cross p d B A u)
              ((W.place (some p)).redArr d (Arr.comp (f (.slot B u)) (F.fam.eval B u))) := by rw [hf.eval B u]
        _ = Arr.comp (Arr.comp (F.fam.cross p d B A u) ((W.place (some p)).redArr d (f (.slot B u))))
              ((W.place (some p)).redArr d (F.fam.eval B u)) := by
              rw [redArr_comp _ d ((h.rf.valid.eval B u).tgt.trans (hf.on (.slot B u)).src.symm),
                  Arr.comp_assoc]
    refine Arr.ext (by rw [Arr.src_comp, Arr.src_comp, (hc_ok.on u).src, src_redArr, (hf.on (.slot B u)).src])
      (by rw [Arr.tgt_comp, Arr.tgt_comp, tgt_redArr, (hf.on (.slot A u)).tgt, (hc_ok.on u).tgt]) fun x => ?_
    have hsrc : ((W.place (some p)).red d (F.fam.S B u)).id x ∈
        ((W.place (some p)).redArr d (F.fam.eval B u)).tgt.full := by
      rw [tgt_redArr, (h.rf.valid.eval B u).tgt]
      exact ((W.place (some p)).red d (F.fam.S B u)).id.apply_mem x
    obtain ⟨y, _, hy⟩ := Arr.mem_im.mp (hepi.symm ▸ hsrc)
    have hval := congrArg (fun a : W.C.Arr => a y) he1
    rw [Arr.comp_apply (g := Arr.comp ((W.place (some p)).redArr d (f (.slot A u))) (F.fam.cross p d B A u)),
        Arr.comp_apply (g := Arr.comp (F.fam.cross p d B A u) ((W.place (some p)).redArr d (f (.slot B u)))),
        hy] at hval
    have h1 := Arr.apply_id (f := Arr.comp ((W.place (some p)).redArr d (f (.slot A u))) (F.fam.cross p d B A u))
      (by rw [Arr.src_comp, (hc_ok.on u).src]) x
    have h2 := Arr.apply_id (f := Arr.comp (F.fam.cross p d B A u) ((W.place (some p)).redArr d (f (.slot B u))))
      (by rw [Arr.src_comp, src_redArr, (hf.on (.slot B u)).src]) x
    exact h1.symm.trans (hval.trans h2)
  obtain ⟨u, hu, huw⟩ := (htail.and (Filter.eventually_ge_atTop w)).exists
  have hradA : ((W.place (some p)).redArr d ((F.fam.slot A).rad q w u)).Iso :=
    h.rf.other A hp hq hne.symm huw d hd
  have hL : Arr.comp ((W.place (some p)).redArr d ((F.fam.slot A).rad q w u))
      (Arr.comp (F.loc p d A w m) (F.fam.cross p d B A w)) =
      Arr.comp ((W.place (some p)).redArr d ((F.fam.slot A).rad q w u))
        (Arr.comp (F.fam.cross p d B A w) (F.loc p d B w m)) := by
    rw [hl A w, hl B w]
    have hcommA : Arr.comp ((W.place (some p)).redArr d ((F.fam.slot A).rad q w u))
        ((W.place (some p)).redArr d (f (.slot A w))) =
        Arr.comp ((W.place (some p)).redArr d (f (.slot A u)))
          ((W.place (some p)).redArr d ((F.fam.slot A).rad q w u)) := by
      rw [← redArr_comp _ d ((hf.on (.slot A w)).tgt.trans ((h.rf.valid.slot A).rad q w u).src.symm),
          ← redArr_comp _ d (((h.rf.valid.slot A).rad q w u).tgt.trans (hf.on (.slot A u)).src.symm),
          (hf.slot A).rad q w u]
    have hcommB : Arr.comp ((W.place (some p)).redArr d ((F.fam.slot B).rad q w u))
        ((W.place (some p)).redArr d (f (.slot B w))) =
        Arr.comp ((W.place (some p)).redArr d (f (.slot B u)))
          ((W.place (some p)).redArr d ((F.fam.slot B).rad q w u)) := by
      rw [← redArr_comp _ d ((hf.on (.slot B w)).tgt.trans ((h.rf.valid.slot B).rad q w u).src.symm),
          ← redArr_comp _ d (((h.rf.valid.slot B).rad q w u).tgt.trans (hf.on (.slot B u)).src.symm),
          (hf.slot B).rad q w u]
    calc Arr.comp ((W.place (some p)).redArr d ((F.fam.slot A).rad q w u))
            (Arr.comp ((W.place (some p)).redArr d (f (.slot A w))) (F.fam.cross p d B A w))
        = Arr.comp (Arr.comp ((W.place (some p)).redArr d ((F.fam.slot A).rad q w u))
            ((W.place (some p)).redArr d (f (.slot A w)))) (F.fam.cross p d B A w) :=
            (Arr.comp_assoc _ _ _).symm
      _ = Arr.comp ((W.place (some p)).redArr d (f (.slot A u)))
            (Arr.comp ((W.place (some p)).redArr d ((F.fam.slot A).rad q w u)) (F.fam.cross p d B A w)) := by
            rw [hcommA, Arr.comp_assoc]
      _ = Arr.comp (Arr.comp ((W.place (some p)).redArr d (f (.slot A u))) (F.fam.cross p d B A u))
            ((W.place (some p)).redArr d ((F.fam.slot B).rad q w u)) := by
            rw [← hc_ok.rad q w u, ← Arr.comp_assoc]
      _ = Arr.comp (Arr.comp (F.fam.cross p d B A u) ((W.place (some p)).redArr d (f (.slot B u))))
            ((W.place (some p)).redArr d ((F.fam.slot B).rad q w u)) := by
            rw [← hl A u, ← hl B u, hu, hl B u]
      _ = Arr.comp (F.fam.cross p d B A u)
            (Arr.comp ((W.place (some p)).redArr d ((F.fam.slot B).rad q w u))
              ((W.place (some p)).redArr d (f (.slot B w)))) := by
            rw [Arr.comp_assoc, ← hcommB]
      _ = Arr.comp (Arr.comp (F.fam.cross p d B A u) ((W.place (some p)).redArr d ((F.fam.slot B).rad q w u)))
            ((W.place (some p)).redArr d (f (.slot B w))) := (Arr.comp_assoc _ _ _).symm
      _ = Arr.comp ((W.place (some p)).redArr d ((F.fam.slot A).rad q w u))
            (Arr.comp (F.fam.cross p d B A w) ((W.place (some p)).redArr d (f (.slot B w)))) := by
            rw [hc_ok.rad q w u, Arr.comp_assoc]
  have hs_eq : (Arr.comp (F.loc p d A w m) (F.fam.cross p d B A w)).src =
      (Arr.comp (F.fam.cross p d B A w) (F.loc p d B w m)).src := by
    rw [Arr.src_comp, Arr.src_comp, (hc_ok.on w).src, ((LocalTheory.law h hp hd).masks B w).on m |>.src]
  have ht_eq : (Arr.comp (F.loc p d A w m) (F.fam.cross p d B A w)).tgt =
      (Arr.comp (F.fam.cross p d B A w) (F.loc p d B w m)).tgt := by
    rw [Arr.tgt_comp, Arr.tgt_comp, ((LocalTheory.law h hp hd).masks A w).on m |>.tgt, (hc_ok.on w).tgt]
  refine Arr.ext hs_eq ht_eq fun x => mono_inj_on hradA.1
    (by rw [src_redArr, ((h.rf.valid.slot A).rad q w u).src, ← ((LocalTheory.law h hp hd).masks A w).on m |>.tgt]
        exact (Arr.comp (F.loc p d A w m) (F.fam.cross p d B A w)).apply_mem x)
    (by rw [src_redArr, ((h.rf.valid.slot A).rad q w u).src, ← (hc_ok.on w).tgt]
        exact (Arr.comp (F.fam.cross p d B A w) (F.loc p d B w m)).apply_mem x)
    (by have := congrArg (fun a : W.C.Arr => a x) hL; simpa only [Arr.comp_apply] using this)

omit h [KernelTheory] [W.Here] in
private theorem masks_im_sub {C : Sheet} [C.Ab] {α : Type*} [MeasurableSpace α]
    {X : C.Ob} {f : Set α → C.Arr} (hf : Masks X f)
    {m n : Set α} (hm : MeasurableSet m) (hn : MeasurableSet n) :
    (f m - f n).im = (f (m ∆ n)).im := by
  have hproj : ∀ {s}, MeasurableSet s → Arr.comp (f s) (f s) = f s := fun {s} hs => by
    rw [← hf.inter hs hs, Set.inter_self]
  have hparI : ∀ s, X.id.Par (f s) := fun s =>
    ⟨(Ob.src_id X).trans (hf.on s).src.symm, (Ob.tgt_id X).trans (hf.on s).tgt.symm⟩
  have hparF : ∀ s1 s2, (f s1).Par (f s2) := fun s1 s2 =>
    ⟨(hf.on s1).src.trans (hf.on s2).src.symm, (hf.on s1).tgt.trans (hf.on s2).tgt.symm⟩
  have hsdiff : ∀ {a b}, MeasurableSet a → MeasurableSet b →
      f (a \ b) = f a - f (a ∩ b) := fun {a b} ha hb => by
    rw [Set.sdiff_eq, hf.inter ha hb.compl, hf.compl hb, hf.inter ha hb]
    exact Arr.ext
      (by rw [Arr.src_comp, Arr.src_sub, Ob.src_id, Arr.src_sub, (hf.on a).src])
      (by rw [Arr.tgt_comp, Arr.tgt_sub, (hf.on a).tgt]) fun x => by
        rw [Arr.comp_apply, Arr.sub_apply (hparI b), map_sub,
            Arr.apply_id (hf.on a).src,
            Arr.sub_apply ⟨(hf.on a).src.trans (by rw [Arr.src_comp, (hf.on b).src]),
              (hf.on a).tgt.trans (by rw [Arr.tgt_comp, (hf.on a).tgt])⟩, Arr.comp_apply]
  have hsub : f m - f n = f (m \ n) - f (n \ m) := by
    rw [hsdiff hm hn, hsdiff hn hm, Set.inter_comm n m]
    have hpM : (f m).Par (f (m ∩ n)) := hparF m (m ∩ n)
    have hpN : (f n).Par (f (m ∩ n)) := hparF n (m ∩ n)
    have hpD : (f m - f (m ∩ n)).Par (f n - f (m ∩ n)) :=
      ⟨by rw [Arr.src_sub, Arr.src_sub, (hf.on m).src, (hf.on n).src],
       by rw [Arr.tgt_sub, Arr.tgt_sub, (hf.on m).tgt, (hf.on n).tgt]⟩
    exact Arr.ext
      (by rw [Arr.src_sub, Arr.src_sub, Arr.src_sub])
      (by rw [Arr.tgt_sub, Arr.tgt_sub, Arr.tgt_sub]) fun x => by
        rw [Arr.sub_apply (hparF m n), Arr.sub_apply hpD,
            Arr.sub_apply hpM, Arr.sub_apply hpN,
            sub_sub_sub_cancel_right]
  have hsq : Arr.comp (f m - f n) (f m - f n) = f (m ∆ n) := by
    have hdisj_eq : f (m \ n ∪ n \ m) = f (m \ n) + f (n \ m) := by
      have ha := hm.diff hn
      have hb := hn.diff hm
      have h1 := hf.compl (ha.compl.inter hb.compl)
      rw [Set.compl_inter, compl_compl, compl_compl, hf.inter ha.compl hb.compl,
          hf.compl ha, hf.compl hb] at h1
      have h0 : f ∅ = X.zero X := by
        have hu := hf.compl MeasurableSet.univ
        rw [Set.compl_univ, hf.univ] at hu
        rw [hu]
        exact Arr.ext (by rw [Arr.src_sub, Ob.src_id, Ob.src_zero])
          (by rw [Arr.tgt_sub, Ob.tgt_id, Ob.tgt_zero]) fun x => by
            rw [Arr.sub_apply ⟨rfl, rfl⟩, sub_self, Ob.zero_apply]
      have h2 : Arr.comp (f (m \ n)) (f (n \ m)) = X.zero X := by
        rw [← hf.inter ha hb, disjoint_sdiff_sdiff.inter_eq, h0]
      rw [h1]
      exact Arr.ext
        (by rw [Arr.src_sub, Ob.src_id, Arr.src_add, (hf.on (m \ n)).src])
        (by rw [Arr.tgt_sub, Ob.tgt_id, Arr.tgt_add, (hf.on (m \ n)).tgt]) fun x => by
          have hfx := congrArg (fun g : C.Arr => g x) h2
          rw [Arr.comp_apply, Ob.zero_apply] at hfx
          rw [Arr.sub_apply ⟨(Ob.src_id X).trans (by rw [Arr.src_comp, Arr.src_sub, Ob.src_id]),
                (Ob.tgt_id X).trans (by rw [Arr.tgt_comp, Arr.tgt_sub, Ob.tgt_id])⟩,
              Arr.comp_apply, Arr.sub_apply (hparI (n \ m)), map_sub,
              Arr.apply_id (by rw [Arr.src_sub, Ob.src_id]),
              Arr.sub_apply (hparI (m \ n)), Arr.sub_apply (hparI (m \ n)),
              show X.id.run ((f (n \ m)).run x) = (f (n \ m)).run x from
                Ob.id_apply (by rw [← (hf.on (n \ m)).tgt]; exact (f (n \ m)).apply_mem x),
              hfx, sub_zero,
              Arr.add_apply (hparF (m \ n) (n \ m))]
          abel
    have hcmn : Arr.comp (f m) (f n) = Arr.comp (f n) (f m) := by
      rw [← hf.inter hm hn, ← hf.inter hn hm, Set.inter_comm]
    rw [show m ∆ n = (m \ n ∪ n \ m) from rfl, hdisj_eq,
        hsdiff hm hn, hsdiff hn hm, hf.inter hm hn, hf.inter hn hm, hcmn]
    exact Arr.ext
      (by rw [Arr.src_comp, Arr.src_sub, Arr.src_add, Arr.src_sub, (hf.on m).src])
      (by rw [Arr.tgt_comp, Arr.tgt_sub, Arr.tgt_add, Arr.tgt_sub, (hf.on m).tgt]) fun x => by
        have hm2 := congrArg (fun g : C.Arr => g x) (hproj hm)
        have hn2 := congrArg (fun g : C.Arr => g x) (hproj hn)
        have hnm := congrArg (fun g : C.Arr => g x) hcmn
        rw [Arr.comp_apply] at hm2 hn2 hnm
        have hpA : (f m - Arr.comp (f n) (f m)).Par (f n - Arr.comp (f n) (f m)) :=
          ⟨by rw [Arr.src_sub, Arr.src_sub, (hf.on m).src, (hf.on n).src],
           by rw [Arr.tgt_sub, Arr.tgt_sub, (hf.on m).tgt, (hf.on n).tgt]⟩
        have hpM : (f m).Par (Arr.comp (f n) (f m)) :=
          ⟨by rw [(hf.on m).src, Arr.src_comp, (hf.on m).src],
           by rw [(hf.on m).tgt, Arr.tgt_comp, (hf.on n).tgt]⟩
        have hpN : (f n).Par (Arr.comp (f n) (f m)) :=
          ⟨by rw [(hf.on n).src, Arr.src_comp, (hf.on m).src],
           by rw [(hf.on n).tgt, Arr.tgt_comp, (hf.on n).tgt]⟩
        rw [Arr.comp_apply, Arr.sub_apply (hparF m n), Arr.sub_apply (hparF m n),
            map_sub, map_sub,
            Arr.add_apply hpA, Arr.sub_apply hpM, Arr.sub_apply hpN]
        simp only [Arr.comp_apply, hm2, hn2, hnm]
        abel
  refine le_antisymm ?_ ?_
  · rw [hsub]
    intro y hy
    obtain ⟨x, _, rfl⟩ := Arr.mem_im.mp hy
    have h1 : f (m \ n) = Arr.comp (f (m ∆ n)) (f (m \ n)) := by
      rw [← hf.inter (hm.symmDiff hn) (hm.diff hn),
          show m ∆ n = (m \ n ∪ n \ m) from rfl,
          Set.inter_eq_right.mpr Set.subset_union_left]
    have h2 : f (n \ m) = Arr.comp (f (m ∆ n)) (f (n \ m)) := by
      rw [← hf.inter (hm.symmDiff hn) (hn.diff hm),
          show m ∆ n = (m \ n ∪ n \ m) from rfl,
          Set.inter_eq_right.mpr Set.subset_union_right]
    rw [Arr.sub_apply (hparF (m \ n) (n \ m))]
    exact (f (m ∆ n)).im.sub_mem
      (by rw [h1, Arr.comp_apply]; exact (f (m ∆ n)).apply_mem_im _)
      (by rw [h2, Arr.comp_apply]; exact (f (m ∆ n)).apply_mem_im _)
  · rw [← hsq]
    exact Arr.im_comp_le_im _ _

omit h [KernelTheory] in
private lemma symmDiff_zero [EvalTheory] [LocalTheory]
    {R : Rotation (W.evalBase P) G} (h : F.Seeded R)
    {p} (hp : p ∈ P) (ω : (W.place (some p)).Ev) (A : Box) {m : Set (Z G)}
    (hm : MeasurableSet m) (i : Integral F m) :
    F.intensity.m (A.profile.piece (((· * R.α ⟨⟨p, hp⟩, ω⟩) ⁻¹' m) ∆ m)) = 0 := by
  let B : Box := ⟨(A.translate (logPrime p)).band, A.h + 1, by linarith [A.h_nonneg]⟩
  have hn : A.translate (↑(1 : ℤ) * logPrime p) ≤ B := by
    rw [Int.cast_one, one_mul]
    exact ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  have hd' : 0 < B.h - A.h := by simp [B]
  let d := logPrime p * min A.nuLo B.nuLo * (B.h - A.h)
  have hd : 0 < d :=
    mul_pos (mul_pos (SeedC04.logPrime_pos p) (lt_min A.nuLo_pos B.nuLo_pos)) hd'
  have hc : Box.Cross p d B A := Box.Cross.of_translate 1 hn le_rfl
  let α := R.α ⟨⟨p, hp⟩, ω⟩
  let t := (· * α) ⁻¹' m
  have ht : MeasurableSet t := (continuous_id.mul continuous_const).measurable hm
  have e : (· * α⁻¹) ⁻¹' t = m := by ext; simp [t]
  have h0 := h.transport.loc_cross hp hd.le ω hc hn 0 ht
  rw [zpow_one, e, ← integral_loc_cross hm i h.toValid hp hd.le hc] at h0
  have hsub_c : Arr.comp (F.loc p d A 0 t) (F.fam.cross p d B A 0) -
      Arr.comp (F.loc p d A 0 m) (F.fam.cross p d B A 0) =
      Arr.comp (F.loc p d A 0 t - F.loc p d A 0 m) (F.fam.cross p d B A 0) := by
    have hparL : (Arr.comp (F.loc p d A 0 t) (F.fam.cross p d B A 0)).Par
        (Arr.comp (F.loc p d A 0 m) (F.fam.cross p d B A 0)) :=
      ⟨by rw [Arr.src_comp, Arr.src_comp],
       by rw [Arr.tgt_comp, Arr.tgt_comp, ((LocalTheory.law h.toValid hp hd.le).masks A 0).on t |>.tgt,
              ((LocalTheory.law h.toValid hp hd.le).masks A 0).on m |>.tgt]⟩
    have hparR : (F.loc p d A 0 t).Par (F.loc p d A 0 m) :=
      ⟨by rw [((LocalTheory.law h.toValid hp hd.le).masks A 0).on t |>.src,
              ((LocalTheory.law h.toValid hp hd.le).masks A 0).on m |>.src],
       by rw [((LocalTheory.law h.toValid hp hd.le).masks A 0).on t |>.tgt,
              ((LocalTheory.law h.toValid hp hd.le).masks A 0).on m |>.tgt]⟩
    exact Arr.ext
      (by rfl)
      (by
        simp only [Arr.tgt_comp, Arr.tgt_sub,
          ((LocalTheory.law h.toValid hp hd.le).masks A 0).on t |>.tgt,
          ((LocalTheory.law h.toValid hp hd.le).masks A 0).on m |>.tgt]) fun x => by
        rw [Arr.sub_apply hparL, Arr.comp_apply, Arr.comp_apply, Arr.comp_apply,
            Arr.sub_apply hparR]
  rw [hsub_c] at h0
  have L := LocalTheory.law h.toValid hp hd.le
  rw [LocLen.arr, Arr.im_comp, epi_im_eq_tgt (weakRF_epi_cross h.rf hp hd.le hc 0),
      Arr.map_full (by
        rw [Arr.src_sub, ((L.masks A 0).on t).src, ((weakRF_isCross h.rf hp hd.le hc).on 0).tgt]),
      masks_im_sub (L.masks A 0) ht hm, ← LocLen.arr, L.len_eval ω A 0 (ht.symmDiff hm),
      h.len_proj A 0 (ht.symmDiff hm)] at h0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hd.ne')).resolve_left h.ρ_pos.ne'

omit h [KernelTheory] in
private theorem witness [EvalTheory] [LocalTheory]
    {R : Rotation (W.evalBase P) G} (h : F.Seeded R)
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {c : Z G → X} (hc : Continuous c)
    (hsplit : ∀ U, IsOpen U → Integral F (c ⁻¹' U)) :
    ∃ z, ∀ x, c z = c (z * R.α x) := by
  let A : Box := ⟨default, 1, zero_le_one⟩
  let μ := factorMeasure F.intensity id A.profile
  have formula : ∀ {m}, MeasurableSet m → μ.real m = F.intensity.m (A.profile.piece m) :=
    fun hm => factor_real F.intensity measurable_id A.profile hm
  have pos : 0 < μ.real univ := by
    rw [formula .univ,
      show A.profile.piece univ = (A.profile : Profile G) from
        Profile.ext fun _ => by rw [Profile.piece_apply _ .univ, indicator_of_mem (mem_univ _)],
      intensity_m_profile]
    exact A.mass_pos.mpr zero_lt_one
  obtain ⟨z, hz⟩ := Measure.nonempty_support (μ := μ) (by rintro e; simp [e] at pos)
  refine ⟨z, ?_⟩
  rintro ⟨⟨q, hq⟩, η⟩
  let α := R.α ⟨⟨q, hq⟩, η⟩
  by_contra ne
  obtain ⟨U, V, hu, hv, u, v, d⟩ := t2_separation ne
  let m := c ⁻¹' U
  let t := (· * α) ⁻¹' m
  have hm := hu.preimage hc
  have ht : MeasurableSet t :=
    (continuous_id.mul continuous_const).measurable hm.measurableSet
  have nil : μ (t ∆ m) = 0 := by
    rw [← measureReal_eq_zero_iff, formula (ht.symmDiff hm.measurableSet)]
    exact symmDiff_zero h hq η A hm.measurableSet (hsplit U hu)
  refine ((Measure.mem_support_iff_forall z).mp hz (t ∆ m) ?_).ne' nil
  have hv' : IsOpen {x | c (x * α) ∈ V} :=
    hv.preimage (hc.comp (continuous_id.mul continuous_const))
  refine Filter.mem_of_superset ((hm.inter hv').mem_nhds ⟨u, v⟩) ?_
  rintro y ⟨yu, yv⟩
  exact mem_symmDiff.mpr (.inr ⟨yu, fun hy => disjoint_left.mp d hy yv⟩)

/-! ### Main provider (ST/Coset/Reconstruct + Provide) -/

omit h [KernelTheory] in
private theorem split [EvalTheory] [SlotTheory] [KernelTheory] [PrSlotTheory] [CheapService]
    {R : Rotation (W.evalBase P) G} (h : F.Seeded R) (full : F.fam.IsRF P)
    {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop)
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {c : Z G → X} (hc : Continuous c)
    (inv : ∀ y ∈ (rotSigma R U).support, ∀ z, c (z / y) = c z)
    {A : Set X} (hA : MeasurableSet A) :
    Integral F (c ⁻¹' A) := by
  have hk := KernelTheory.law h.toValid
  refine integral_of_tomography h.toValid full (hc.measurable hA) fun w => ?_
  rcases le_or_gt w 0 with hw | hw
  · exact tomography_nonpos h.toValid hw
  obtain ⟨B, hB⟩ := frame_exists hw
  have laws := valid_tapeLaws h.toValid hw
  have kill := tripleKill_of_cheap laws hU (fun _ => isOpen_rotExcess R U w)
    (CheapService.cheap h hU hw)
  have mt := rotSigma_time R hU
  have sep := CheapService.negativeSep h hw
  have blind : ∀ {D}, MeasurableSet D →
      Blind F w (c ⁻¹' D) (F.ker w (B.profile.piece (c ⁻¹' D))) := fun hd => {
    clear := clear_approx h.toValid w _ (cheap_approx mt laws kill hc inv sep hd hB)
    le := blind_lat laws (hc.measurable hd) (fun _ => frame_eq mt laws kill hc inv hd hB)
    eq := ⟨B, rfl⟩ }
  refine ⟨_, _, blind hA, blind hA.compl, ?_⟩
  rw [← hk.ker_zero w]
  exact pair_lat laws (hc.measurable hA) hB

omit h [KernelTheory] [W.Here] in
theorem provide [EvalTheory] : CosetService := by
  letI : SlotTheory := slotTheory
  letI : LocalTheory := localTheory
  letI : KernelTheory := kernelTheory
  letI : PrSlotTheory := prSlotTheory
  letI : CheapService := cheapProof
  exact {
    hasTurns := fun {W} _ _ {P G H F R} h full s mem => by
      obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℝ)
      have hs := support_rotSigma_phase R hU (cosetSub_closed G H) mem
      haveI : IsClosed (cosetSub G H : Set G) := cosetSub_closed G H
      haveI : T2Space (G ⧸ cosetSub G H) := by infer_instance
      let c : Z G → G ⧸ cosetSub G H := fun z => QuotientGroup.mk z.g
      have hc : Continuous c := QuotientGroup.continuous_mk.comp Z.continuous_g
      have inv : ∀ y ∈ (rotSigma R U).support, ∀ z, c (z / y) = c z := fun y hy z => by
        symm
        apply QuotientGroup.eq.mpr
        rw [z_g_div, div_eq_mul_inv, inv_mul_cancel_left]
        exact (cosetSub G H).inv_mem (hs hy)
      obtain ⟨f, hf, e⟩ := cosetGauge_factor s
      intro m hm
      change Integral F (s.event m)
      have he : s.event m = c ⁻¹' (f ⁻¹' m) := by ext; simp [c, e, CosetGauge.event]
      rw [he]
      exact split h full hU hc inv (hf hm)
    coset := fun {W} _ _ {P G F R} h full U hU H hH hs => by
      haveI : IsTopologicalGroup (Z G) := z_isTopologicalGroup G
      haveI : IsClosed (H : Set (Z G)) := hH
      haveI : CompactSpace (Z G ⧸ H) := compactSpace_coset (rotSigma_time R hU) H hs
      haveI : T2Space (Z G ⧸ H) := by infer_instance
      letI : MeasurableSpace (Z G ⧸ H) := borel (Z G ⧸ H)
      haveI : BorelSpace (Z G ⧸ H) := ⟨rfl⟩
      let c : Z G → Z G ⧸ H := QuotientGroup.mk
      have hc : Continuous c := QuotientGroup.continuous_mk
      have inv : ∀ y ∈ (rotSigma R U).support, ∀ z, c (z / y) = c z := fun y hy z => by
        symm
        apply QuotientGroup.eq.mpr
        rw [div_eq_mul_inv, inv_mul_cancel_left]
        exact H.inv_mem (hs hy)
      obtain ⟨z, hz⟩ := witness h hc fun _ ha => split h full hU hc inv ha.measurableSet
      intro x
      have := QuotientGroup.eq.mp (hz x)
      rwa [inv_mul_cancel_left] at this
  }

end Conjectures.Bsd.ClosureStFinishService.CosetProof
