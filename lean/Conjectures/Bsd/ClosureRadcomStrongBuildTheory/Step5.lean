import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step4

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
-- C03.Coh.IntervalIntegral
section
namespace Conjectures.Bsd.SeedC03.Coh

open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {A B D : W.C.Ob} {X Y : W.G.Cut}
  {f g : W.G.Arr} {i p : W.C.Arr}

variable (W) in
theorem integral_cancel_mono (hd : W.Bundle D)
    (hi : (Arr.On (i)  (B)  (D))) (hm : i.Mono) (hs : W.Saturated D i.im)
    (ht : f.tgt = W.η.ob B) :
    W.Integral A D ((Arr.comp (W.η.arr i)  (f))) ↔ W.Integral A B f := by
  have hb := hd.of_mono hi hm
  refine ⟨fun h => ?_, fun h => (W.integral_eta hb hd hi).comp h⟩
  obtain ⟨j, hj, he⟩ := h.lift
  have : j.im ≤ i.im := by
    (focus (rewrite [hs.le_iff, W.η.cut_imT, W.η.cut_imT, he]; rotate_left; exact le_trans (Arr.im_le_full j) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full D) (And.right (Iff.mp Arr.on_iff hj))) (le_refl (Ob.full D)))))
    exact Arr.im_comp_le_im ..
  obtain ⟨k, hk, hk'⟩ := (Arr.exists_comp_eq_iff hm (by exact Eq.trans (And.right (Iff.mp Arr.on_iff hj)) (Eq.symm (And.right (Iff.mp Arr.on_iff hi))))).mpr this
  refine W.integral h.left hb (show (Arr.On (k)  (A)  (B)) by exact Iff.mpr Arr.on_iff ⟨Eq.trans (And.left (Iff.mp Arr.on_iff hk)) (And.left (Iff.mp Arr.on_iff hj)), Eq.trans (And.right (Iff.mp Arr.on_iff hk)) (And.left (Iff.mp Arr.on_iff hi))⟩)
    ((W.η.mono_arrT hm).cancel (by exact Eq.trans (Eq.trans (Map.tgt_arr (η W) k) (congrArg (fun x => (η W).5 x) (Eq.trans (And.right (Iff.mp Arr.on_iff hk)) (And.left (Iff.mp Arr.on_iff hi))))) (Eq.symm (Eq.trans (Map.src_arr (η W) i) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp Arr.on_iff hi)))))) (by exact Eq.trans ht (Eq.symm (Eq.trans (Map.src_arr (η W) i) (congrArg (fun x => (η W).5 x) (And.left (Iff.mp Arr.on_iff hi)))))) ?_)
  (focus (rewrite [← W.η.arr_compT, hk', he]; rotate_left; exact Eq.trans (Eq.trans (And.right (Iff.mp Arr.on_iff hk)) (And.left (Iff.mp Arr.on_iff hi))) (Eq.symm (And.left (Iff.mp Arr.on_iff hi))); with_reducible rfl))

variable (W) in
theorem integral_cancel_epi (ha : W.Bundle A) (hb : W.Bundle B)
    (hp : (Arr.On (p)  (A)  (B))) (he : p.Epi) (hs : f.src = W.η.ob B) :
    W.Integral A D ((Arr.comp (f)  (W.η.arr p))) ↔ W.Integral B D f := by
  refine ⟨fun h => ?_, fun h => h.comp (W.integral_eta ha hb hp)⟩
  obtain ⟨j, hj, hj'⟩ := h.lift
  have : p.ker ≤ j.ker := by
    (focus (rewrite [(h.right.saturated_ker hj).le_iff, W.η.cut_kerT, W.η.cut_kerT, hj']; rotate_left; exact le_trans (Arr.ker_le_full p) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) (And.left (Iff.mp Arr.on_iff hp))) (le_refl (Ob.full A)))))
    exact Arr.ker_le_ker_comp ..
  obtain ⟨k, hk, hk'⟩ := (Arr.exists_eq_comp_iff he (by exact Eq.trans (And.left (Iff.mp Arr.on_iff hj)) (Eq.symm (And.left (Iff.mp Arr.on_iff hp))))).mpr this
  refine W.integral hb h.right (show (Arr.On (k)  (B)  (D)) by exact Iff.mpr Arr.on_iff ⟨Eq.trans (And.left (Iff.mp Arr.on_iff hk)) (And.right (Iff.mp Arr.on_iff hp)), Eq.trans (And.right (Iff.mp Arr.on_iff hk)) (And.right (Iff.mp Arr.on_iff hj))⟩)
    ((W.η.epi_arrT he).cancel (by exact Eq.trans (Eq.trans (Map.tgt_arr (η W) p) (congrArg (fun x => (η W).5 x) (And.right (Iff.mp Arr.on_iff hp)))) (Eq.symm (Eq.trans (Map.src_arr (η W) k) (congrArg (fun x => (η W).5 x) (Eq.trans (And.left (Iff.mp Arr.on_iff hk)) (And.right (Iff.mp Arr.on_iff hp))))))) (by exact Eq.trans (Eq.trans (Map.tgt_arr (η W) p) (congrArg (fun x => (η W).5 x) (And.right (Iff.mp Arr.on_iff hp)))) (Eq.symm hs)) ?_)
  (focus (rewrite [← W.η.arr_compT, hk', hj']; rotate_left; exact Eq.trans (And.right (Iff.mp Arr.on_iff hp)) (Eq.symm (Eq.trans (And.left (Iff.mp Arr.on_iff hk)) (And.right (Iff.mp Arr.on_iff hp)))); with_reducible rfl))

theorem Integral.reg_map (h : W.Integral A B f) (hx : W.Reg A X) :
    W.Reg B (f.map X) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hx.map h.right hj

theorem Integral.reg_comap (h : W.Integral A B f) (hy : W.Reg B Y) :
    W.Reg A (f.comap Y) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hy.comap h.left hj

theorem Integral.le_deg_map (h : W.Integral A B f) (m : f.Mono) (hx : W.Reg A X) :
    W.deg A X ≤ W.deg B (f.map X) := by
  obtain ⟨j, hj, rfl⟩ := h.lift
  exact hx.le_deg_map hj (h.left.mono hj.src m)

theorem Isom.deg_map (h : W.Isom A B f) (hx : W.Reg A X) :
    W.deg B (f.map X) = W.deg A X :=
  (congrArg (fun g : W.G.Arr => W.deg B (g.map X)) h.eta_lift.symm).trans
    (hx.deg_map_of_iso (W.lift_on ..) h.iso_lift)

theorem Below.host_iff (h : W.Below A B) : W.Host A X ↔ W.Host B X :=
  ⟨fun hx => ⟨h.right, h.eta ▸ hx.le⟩, fun hx => ⟨h.left, h.eta.symm ▸ hx.le⟩⟩

theorem Below.reg_iff (h : W.Below A B) : W.Reg A X ↔ W.Reg B X := by
  constructor
  · intro hx
    have := h.reg_map hx
    rwa [Ob.map_id, inf_of_le_left hx.le] at this
  · intro hx
    have := h.reg_comap hx
    rwa [h.eta, Ob.comap_id, inf_of_le_left hx.le] at this

theorem Below.visible_iff (h : W.Below A B) : W.Visible A X ↔ W.Visible B X := by
  have e : {Y | W.Reg A Y} = {Y | W.Reg B Y} := Set.ext fun _ => h.reg_iff
  exact ⟨fun hx => ⟨h.host_iff.mp hx.toHost, e ▸ hx.mem_closure⟩,
    fun hx => ⟨h.host_iff.mpr hx.toHost, e.symm ▸ hx.mem_closure⟩⟩

theorem Below.deg_le (h : W.Below A B) (hx : W.Reg A X) :
    W.deg A X ≤ W.deg B X := by
  have := h.le_deg_map (by exact Arr.Iso.mono (Ob.iso_id (Map.ob (η W) A))) hx
  rwa [Ob.map_id, inf_of_le_left hx.le] at this

variable [W.Strict]

namespace Reg
variable (hx : W.Reg A X)
include hx

theorem integral_incl :
    W.Integral (W.pre A X) A ((W.η.ob A).incl X) :=
  W.integral hx.bundle_pre hx.bundle (W.inc_on ..) hx.eta_inc

theorem integral_proj :
    W.Integral A (W.post A X) ((W.η.ob A).proj X) :=
  W.integral hx.bundle hx.bundle_post (W.proj_on ..) hx.eta_proj

theorem lift_incl : W.lift (W.pre A X) A ((W.η.ob A).incl X) = W.inc A X :=
  W.lift_eq hx.bundle_pre hx.bundle (W.inc_on ..) hx.eta_inc

theorem lift_proj : W.lift A (W.post A X) ((W.η.ob A).proj X) = W.proj A X :=
  W.lift_eq hx.bundle hx.bundle_post (W.proj_on ..) hx.eta_proj

theorem integral_incl_comp (ht : f.tgt = (W.η.ob A).sub X) :
    W.Integral B A ((Arr.comp ((W.η.ob A).incl X)  (f))) ↔ W.Integral B (W.pre A X) f := by
  rw [← hx.eta_inc]
  exact W.integral_cancel_mono hx.bundle (W.inc_on ..) (by exact mono_inc W A X) hx.saturated_inc
    (ht.trans hx.eta_pre.symm)

theorem integral_comp_proj (hs : f.src = (W.η.ob A).quot X) :
    W.Integral A B ((Arr.comp (f)  ((W.η.ob A).proj X))) ↔ W.Integral (W.post A X) B f := by
  rw [← hx.eta_proj]
  exact W.integral_cancel_epi hx.bundle hx.bundle_post (W.proj_on ..)
    (by exact epi_proj W A X) (hs.trans hx.eta_post.symm)

end Reg

namespace Integral

variable (h : W.Integral A B f) (hx : W.Reg A X) (hy : W.Reg B Y)
  (le : f.map X ≤ Y)

include h hx hy le

theorem eta_preMap_lift :
    W.η.arr (W.preMap (W.lift A B f) X Y) = f.subMap X Y := by
  rw [W.eta_preMap (W.lift_on ..) hx hy, h.eta_lift]
  rwa [h.eta_lift]

theorem eta_postMap_lift :
    W.η.arr (W.postMap (W.lift A B f) X Y) = f.quotMap X Y := by
  rw [W.eta_postMap (W.lift_on ..) hx hy, h.eta_lift]
  rwa [h.eta_lift]

theorem subMap : W.Integral (W.pre A X) (W.pre B Y) (f.subMap X Y) :=
  W.integral hx.bundle_pre hy.bundle_pre (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_preMap W (Coh.lift W A B f) X Y) (congrArg (fun x => pre W x X) (src_lift W A B f)), Eq.trans (tgt_preMap W (Coh.lift W A B f) X Y) (congrArg (fun x => pre W x Y) (tgt_lift W A B f))⟩) (h.eta_preMap_lift hx hy le)

theorem lift_subMap :
    W.lift (W.pre A X) (W.pre B Y) (f.subMap X Y) = W.preMap (W.lift A B f) X Y :=
  W.lift_eq hx.bundle_pre hy.bundle_pre (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_preMap W (Coh.lift W A B f) X Y) (congrArg (fun x => pre W x X) (src_lift W A B f)), Eq.trans (tgt_preMap W (Coh.lift W A B f) X Y) (congrArg (fun x => pre W x Y) (tgt_lift W A B f))⟩) (h.eta_preMap_lift hx hy le)

theorem quotMap : W.Integral (W.post A X) (W.post B Y) (f.quotMap X Y) :=
  W.integral hx.bundle_post hy.bundle_post (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_postMap W (Coh.lift W A B f) X Y) (congrArg (fun x => post W x X) (src_lift W A B f)), Eq.trans (tgt_postMap W (Coh.lift W A B f) X Y) (congrArg (fun x => post W x Y) (tgt_lift W A B f))⟩) (h.eta_postMap_lift hx hy le)

theorem lift_quotMap :
    W.lift (W.post A X) (W.post B Y) (f.quotMap X Y) = W.postMap (W.lift A B f) X Y :=
  W.lift_eq hx.bundle_post hy.bundle_post (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_postMap W (Coh.lift W A B f) X Y) (congrArg (fun x => post W x X) (src_lift W A B f)), Eq.trans (tgt_postMap W (Coh.lift W A B f) X Y) (congrArg (fun x => post W x Y) (tgt_lift W A B f))⟩) (h.eta_postMap_lift hx hy le)

end Integral

namespace Isom

theorem subMap (h : W.Isom A B f) (hx : W.Reg A X) (e : f.map X = Y) :
    W.Isom (W.pre A X) (W.pre B Y) (f.subMap X Y) := by
  subst Y
  have hy := h.reg_map hx
  apply (h.toIntegral.subMap hx hy le_rfl).isom (h.iso.subMap rfl)
  rw [hy.d_pre, hx.d_pre, h.deg_map hx]

theorem quotMap (h : W.Isom A B f) (hx : W.Reg A X) (e : f.map X = Y) :
    W.Isom (W.post A X) (W.post B Y) (f.quotMap X Y) := by
  subst Y
  have hy := h.reg_map hx
  apply (h.toIntegral.quotMap hx hy le_rfl).isom
    (h.iso.quotMap (by rw [h.on.src]; exact hx.le) rfl)
  rw [hy.d_post, hx.d_post, h.deg_map hx, h.d]

end Isom

namespace Below

variable (h : W.Below A B) (hx : W.Reg A X)
include h hx

theorem eta_preMap_incl :
    W.η.arr (W.preMap (W.incl A B) X X) = (W.η.ob (W.pre A X)).id := by
  rw [W.eta_preMap (W.incl_bundle_on ..) hx (h.reg_iff.mp hx), h.eta_incl,
    Arr.subMap_id, hx.eta_pre]
  rw [h.eta_incl, Ob.map_id]
  exact inf_le_left

theorem pre : W.Below (W.pre A X) (W.pre B X) :=
  W.below hx.bundle_pre (h.reg_iff.mp hx).bundle_pre
    (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_preMap W (incl W A B) X X) (congrArg (fun x => Coh.pre W x X) (src_incl_bundle W A B)), Eq.trans (tgt_preMap W (incl W A B) X X) (congrArg (fun x => Coh.pre W x X) (tgt_incl_bundle W A B))⟩) (h.eta_preMap_incl hx)

theorem incl_pre :
    W.incl (W.pre A X) (W.pre B X) = W.preMap (W.incl A B) X X :=
  W.incl_eq hx.bundle_pre (h.reg_iff.mp hx).bundle_pre
    (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_preMap W (incl W A B) X X) (congrArg (fun x => Coh.pre W x X) (src_incl_bundle W A B)), Eq.trans (tgt_preMap W (incl W A B) X X) (congrArg (fun x => Coh.pre W x X) (tgt_incl_bundle W A B))⟩) (h.eta_preMap_incl hx)

theorem eta_postMap_incl :
    W.η.arr (W.postMap (W.incl A B) X X) = (W.η.ob (W.post A X)).id := by
  rw [W.eta_postMap (W.incl_bundle_on ..) hx (h.reg_iff.mp hx), h.eta_incl,
    Arr.quotMap_id, hx.eta_post]
  rw [h.eta_incl, Ob.map_id]
  exact inf_le_left

theorem post : W.Below (W.post A X) (W.post B X) :=
  W.below hx.bundle_post (h.reg_iff.mp hx).bundle_post
    (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_postMap W (incl W A B) X X) (congrArg (fun x => Coh.post W x X) (src_incl_bundle W A B)), Eq.trans (tgt_postMap W (incl W A B) X X) (congrArg (fun x => Coh.post W x X) (tgt_incl_bundle W A B))⟩) (h.eta_postMap_incl hx)

theorem incl_post :
    W.incl (W.post A X) (W.post B X) = W.postMap (W.incl A B) X X :=
  W.incl_eq hx.bundle_post (h.reg_iff.mp hx).bundle_post
    (by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_postMap W (incl W A B) X X) (congrArg (fun x => Coh.post W x X) (src_incl_bundle W A B)), Eq.trans (tgt_postMap W (incl W A B) X X) (congrArg (fun x => Coh.post W x X) (tgt_incl_bundle W A B))⟩) (h.eta_postMap_incl hx)

theorem deg_diff_le :
    W.deg B X - W.deg A X ≤ W.d B - W.d A := by
  have := (h.post hx).d_le
  rw [hx.d_post, (h.reg_iff.mp hx).d_post] at this
  rw [sub_le_sub_iff, add_comm]
  exact sub_le_sub_iff.mp this

end Below
end Conjectures.Bsd.SeedC03.Coh
end
-- C03.Coh.IntAdd
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob

variable (W : Coh) [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}

theorem integral_fst (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral ((HasPlus.plus (A)  (B))) A ((W.η.ob A).fst (W.η.ob B)) :=
  W.integral (ha.plus hb) ha (by exact Iff.mpr on_iff ⟨src_fst A B, tgt_fst A B⟩) (W.η.arr_fstT A B)

theorem lift_fst (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift ((HasPlus.plus (A)  (B))) A ((W.η.ob A).fst (W.η.ob B)) = A.fst B :=
  W.lift_eq (ha.plus hb) ha (by exact Iff.mpr on_iff ⟨src_fst A B, tgt_fst A B⟩) (W.η.arr_fstT A B)

theorem integral_snd (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral ((HasPlus.plus (A)  (B))) B ((W.η.ob A).snd (W.η.ob B)) :=
  W.integral (ha.plus hb) hb (by exact Iff.mpr on_iff ⟨src_snd A B, tgt_snd A B⟩) (W.η.arr_sndT A B)

theorem lift_snd (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift ((HasPlus.plus (A)  (B))) B ((W.η.ob A).snd (W.η.ob B)) = A.snd B :=
  W.lift_eq (ha.plus hb) hb (by exact Iff.mpr on_iff ⟨src_snd A B, tgt_snd A B⟩) (W.η.arr_sndT A B)

theorem integral_inl (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral A ((HasPlus.plus (A)  (B))) ((W.η.ob A).inl (W.η.ob B)) :=
  W.integral ha (ha.plus hb) (by exact Iff.mpr on_iff ⟨src_inl A B, tgt_inl A B⟩) (W.η.arr_inlT A B)

theorem lift_inl (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift A ((HasPlus.plus (A)  (B))) ((W.η.ob A).inl (W.η.ob B)) = A.inl B :=
  W.lift_eq ha (ha.plus hb) (by exact Iff.mpr on_iff ⟨src_inl A B, tgt_inl A B⟩) (W.η.arr_inlT A B)

theorem integral_inr (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral B ((HasPlus.plus (A)  (B))) ((W.η.ob A).inr (W.η.ob B)) :=
  W.integral hb (ha.plus hb) (by exact Iff.mpr on_iff ⟨src_inr A B, tgt_inr A B⟩) (W.η.arr_inrT A B)

theorem lift_inr (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift B ((HasPlus.plus (A)  (B))) ((W.η.ob A).inr (W.η.ob B)) = A.inr B :=
  W.lift_eq hb (ha.plus hb) (by exact Iff.mpr on_iff ⟨src_inr A B, tgt_inr A B⟩) (W.η.arr_inrT A B)

variable {W}

namespace Integral

private theorem pair_both (h : W.Integral A B f) (k : W.Integral A D g) :
    W.Integral A ((HasPlus.plus (B)  (D))) (f.pair g) ∧
      W.lift A ((HasPlus.plus (B)  (D))) (f.pair g) = (W.lift A B f).pair (W.lift A D g) := by
  apply W.integral_and_lift h.left (h.right.plus k.right) (by exact Iff.mpr on_iff ⟨Eq.trans (src_pair (Coh.lift W A B f) (Coh.lift W A D g)) (src_lift W A B f), Eq.trans (tgt_pair (Coh.lift W A B f) (Coh.lift W A D g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (tgt (Coh.lift W A D g))) (tgt_lift W A B f)) (congrArg (fun x => HasPlus.plus B x) (tgt_lift W A D g)))⟩)
  (focus (rewrite [W.η.arr_pair, h.eta_lift, k.eta_lift]; rotate_left; exact Eq.trans (src_lift W A B f) (Eq.symm (src_lift W A D g)); exact Map.dom_all (η W) (src (Coh.lift W A B f)); exact Map.dom_all (η W) (tgt (Coh.lift W A B f)); exact Map.dom_all (η W) (tgt (Coh.lift W A D g)); with_reducible rfl))

theorem pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.Integral A ((HasPlus.plus (B)  (D))) (f.pair g) :=
  (pair_both h k).1

theorem lift_pair (h : W.Integral A B f) (k : W.Integral A D g) :
    W.lift A ((HasPlus.plus (B)  (D))) (f.pair g) = (W.lift A B f).pair (W.lift A D g) :=
  (pair_both h k).2

private theorem copair_both (h : W.Integral A B f) (k : W.Integral C B g) :
    W.Integral ((HasPlus.plus (A)  (C))) B (f.copair g) ∧
      W.lift ((HasPlus.plus (A)  (C))) B (f.copair g) = (W.lift A B f).copair (W.lift C B g) := by
  apply W.integral_and_lift (h.left.plus k.left) h.right (by exact Iff.mpr on_iff ⟨Eq.trans (src_copair (Coh.lift W A B f) (Coh.lift W C B g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (Coh.lift W C B g))) (src_lift W A B f)) (congrArg (fun x => HasPlus.plus A x) (src_lift W C B g))), Eq.trans (tgt_copair (Coh.lift W A B f) (Coh.lift W C B g)) (tgt_lift W A B f)⟩)
  (focus (rewrite [W.η.arr_copair, h.eta_lift, k.eta_lift]; rotate_left; exact Eq.trans (tgt_lift W A B f) (Eq.symm (tgt_lift W C B g)); exact Map.dom_all (η W) (src (Coh.lift W A B f)); exact Map.dom_all (η W) (src (Coh.lift W C B g)); exact Map.dom_all (η W) (tgt (Coh.lift W A B f)); with_reducible rfl))

theorem copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.Integral ((HasPlus.plus (A)  (C))) B (f.copair g) :=
  (copair_both h k).1

theorem lift_copair (h : W.Integral A B f) (k : W.Integral C B g) :
    W.lift ((HasPlus.plus (A)  (C))) B (f.copair g) = (W.lift A B f).copair (W.lift C B g) :=
  (copair_both h k).2

private theorem plus_both (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral ((HasPlus.plus (A)  (C))) ((HasPlus.plus (B)  (D))) ((HasPlus.plus (f)  (g))) ∧
      W.lift ((HasPlus.plus (A)  (C))) ((HasPlus.plus (B)  (D))) ((HasPlus.plus (f)  (g))) = (HasPlus.plus ((W.lift A B f))  ((W.lift C D g))) := by
  apply W.integral_and_lift (h.left.plus k.left) (h.right.plus k.right) (by exact Iff.mpr on_iff ⟨Eq.trans (src_plus (Coh.lift W A B f) (Coh.lift W C D g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (Coh.lift W C D g))) (src_lift W A B f)) (congrArg (fun x => HasPlus.plus A x) (src_lift W C D g))), Eq.trans (tgt_plus (Coh.lift W A B f) (Coh.lift W C D g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (tgt (Coh.lift W C D g))) (tgt_lift W A B f)) (congrArg (fun x => HasPlus.plus B x) (tgt_lift W C D g)))⟩)
  (focus (rewrite [W.η.arr_plus, h.eta_lift, k.eta_lift]; rotate_left; exact Map.dom_all (η W) (src (Coh.lift W A B f)); exact Map.dom_all (η W) (tgt (Coh.lift W A B f)); exact Map.dom_all (η W) (src (Coh.lift W C D g)); exact Map.dom_all (η W) (tgt (Coh.lift W C D g)); with_reducible rfl))

theorem plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral ((HasPlus.plus (A)  (C))) ((HasPlus.plus (B)  (D))) ((HasPlus.plus (f)  (g))) :=
  (plus_both h k).1

theorem lift_plus (h : W.Integral A B f) (k : W.Integral C D g) :
    W.lift ((HasPlus.plus (A)  (C))) ((HasPlus.plus (B)  (D))) ((HasPlus.plus (f)  (g))) = (HasPlus.plus ((W.lift A B f))  ((W.lift C D g))) :=
  (plus_both h k).2

end Integral

theorem Isom.plus (h : W.Isom A B f) (k : W.Isom C D g) :
    W.Isom ((HasPlus.plus (A)  (C))) ((HasPlus.plus (B)  (D))) ((HasPlus.plus (f)  (g))) := by
  refine ⟨h.toIntegral.plus k.toIntegral, ?_⟩
  rw [h.lift_plus k.toIntegral]
  exact h.iso_lift.plus k.iso_lift

namespace Below

theorem plus (h : W.Below A B) (k : W.Below C D) : W.Below ((HasPlus.plus (A)  (C))) ((HasPlus.plus (B)  (D))) := by
  refine ⟨?_⟩
  rw [W.η.ob_plusT, ← id_plus_id]
  exact h.toIntegral.plus k.toIntegral

theorem incl_plus (h : W.Below A B) (k : W.Below C D) :
    W.incl ((HasPlus.plus (A)  (C))) ((HasPlus.plus (B)  (D))) = (HasPlus.plus (W.incl A B)  (W.incl C D)) := by
  rw [incl, W.η.ob_plusT, ← id_plus_id]
  exact h.lift_plus k.toIntegral

end Below

end Conjectures.Bsd.SeedC03.Coh
end
-- Cat.Structural.Plus
section
namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

variable {C : Sheet}

section
variable {X Y Z : C.Ob} {f g : C.Arr}

theorem Arr.ext_zip (hf : (Arr.On (f)  ((HasPlus.plus (X)  (Y)))  (Z))) (hg : (Arr.On (g)  ((HasPlus.plus (X)  (Y)))  (Z)))
    (he : ∀ x ∈ X.full, ∀ y ∈ Y.full, f (X.zip Y x y) = g (X.zip Y x y)) : f = g := by
  refine ext (by exact Eq.trans (And.left (Iff.mp on_iff hf)) (Eq.symm (And.left (Iff.mp on_iff hg)))) (by exact Eq.trans (And.right (Iff.mp on_iff hf)) (Eq.symm (And.right (Iff.mp on_iff hg)))) fun x => ?_
  rw [← apply_id hf.src x, ← apply_id hg.src x, ← zip_fst_snd]
  exact he _ (by exact Cut.wt_mem (apply_mem (Ob.fst X Y) x) (Eq.mpr (congrArg (fun x => full x ≤ full X) (tgt_fst X Y)) (le_refl (full X)))) _ (by exact Cut.wt_mem (apply_mem (Ob.snd X Y) x) (Eq.mpr (congrArg (fun x => full x ≤ full Y) (tgt_snd X Y)) (le_refl (full Y))))

theorem Ob.zip_eq_zero_iff {x y} (hx : x ∈ X.full) (hy : y ∈ Y.full) :
    X.zip Y x y = 0 ↔ x = 0 ∧ y = 0 := by
  simpa [zip_zero_zero] using zip_eq_iff hx hy (X.full.zero_mem) (Y.full.zero_mem)

end

namespace Ob

variable (X Y Z : C.Ob)

@[simp] theorem src_plusSwap : (X.plusSwap Y).src = (HasPlus.plus (X)  (Y)) := rfl
@[simp] theorem tgt_plusSwap : (X.plusSwap Y).tgt = (HasPlus.plus (Y)  (X)) := rfl

@[simp] theorem fst_plusSwap : (Arr.comp (Y.fst X)  (X.plusSwap Y)) = X.snd Y :=
  fst_comp_pair rfl rfl

@[simp] theorem snd_plusSwap : (Arr.comp (Y.snd X)  (X.plusSwap Y)) = X.fst Y :=
  snd_comp_pair rfl rfl rfl

@[simp] theorem plusSwap_zip (x y : C.El) :
    X.plusSwap Y (X.zip Y x y) = Y.zip X y x := by
  simp [plusSwap, pair_apply']

@[simp] theorem plusSwap_inl : (Arr.comp (X.plusSwap Y)  (X.inl Y)) = Y.inr X := by
  refine Arr.ext rfl rfl fun x => ?_
  simpa [comp_apply] using X.plusSwap_zip Y x 0

@[simp] theorem plusSwap_inr : (Arr.comp (X.plusSwap Y)  (X.inr Y)) = Y.inl X := by
  refine Arr.ext rfl rfl fun y => ?_
  simpa [comp_apply] using X.plusSwap_zip Y 0 y

@[simp] theorem plusSwap_plusSwap : (Arr.comp (Y.plusSwap X)  (X.plusSwap Y)) = ((HasPlus.plus (X)  (Y))).id := by
  refine Arr.ext_zip ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ?_
  intros
  rw [comp_apply, plusSwap_zip, plusSwap_zip, id_zip]

@[simp] theorem iso_plusSwap : (X.plusSwap Y).Iso :=
  ⟨mono_of_left_inv (X.plusSwap_plusSwap Y), epi_of_right_inv (Y.plusSwap_plusSwap X)⟩

@[simp] theorem inv_plusSwap : (X.plusSwap Y).inv = Y.plusSwap X :=
  (X.iso_plusSwap Y).inv_eq_of_right rfl (Y.plusSwap_plusSwap X)

@[simp] theorem map_plusSwap_box (U V : C.Cut) :
    (X.plusSwap Y).map (X.box Y U V) = Y.box X V U := by
  simp only [box, map_sup, ← map_comp, plusSwap_inl, plusSwap_inr]
  exact sup_comm ..

@[simp] theorem comap_plusSwap_box (U V : C.Cut) :
    (X.plusSwap Y).comap (Y.box X V U) = X.box Y U V := by
  rw [← (iso_plusSwap ..).map_inv, inv_plusSwap, map_plusSwap_box]

@[simp] theorem src_plusAssoc : (X.plusAssoc Y Z).src = (HasPlus.plus (((HasPlus.plus (X)  (Y))))  (Z)) := rfl
@[simp] theorem tgt_plusAssoc : (X.plusAssoc Y Z).tgt = (HasPlus.plus (X)  ((HasPlus.plus (Y)  (Z)))) := rfl

@[simp] theorem plusAssoc_zip (x y z : C.El) :
    X.plusAssoc Y Z (((HasPlus.plus (X)  (Y))).zip Z (X.zip Y x y) z) =
      X.zip ((HasPlus.plus (Y)  (Z))) x (Y.zip Z y z) := by
  simp [plusAssoc, pair_apply']

@[simp] theorem iso_plusAssoc : (X.plusAssoc Y Z).Iso := by
  constructor
  · rw [mono_iff, src_plusAssoc]
    intro a ha e
    obtain ⟨b,hb,z,hz,rfl⟩ := exists_zip ha
    obtain ⟨x,hx,y,hy,rfl⟩ := exists_zip hb
    rw [plusAssoc_zip, zip_eq_zero_iff hx (zip_mem ..), zip_eq_zero_iff hy hz] at e
    rw [e.1, e.2.1, e.2.2, zip_zero_zero, zip_zero_zero]
  · rw [epi_iff, src_plusAssoc, tgt_plusAssoc]
    intro a ha
    obtain ⟨x,-,b,hb,rfl⟩ := exists_zip ha
    obtain ⟨y,-,z,-,rfl⟩ := exists_zip hb
    exact ⟨_, zip_mem .., plusAssoc_zip ..⟩

@[simp] theorem inv_plusAssoc_zip (x y z : C.El) :
    (X.plusAssoc Y Z).inv (X.zip ((HasPlus.plus (Y)  (Z))) x (Y.zip Z y z)) =
      ((HasPlus.plus (X)  (Y))).zip Z (X.zip Y x y) z := by
  rw [← plusAssoc_zip, (iso_plusAssoc ..).inv_apply_apply (zip_mem ..)]

@[simp] theorem map_plusAssoc_box (U V W : C.Cut) :
    (X.plusAssoc Y Z).map (((HasPlus.plus (X)  (Y))).box Z (X.box Y U V) W) =
      X.box ((HasPlus.plus (Y)  (Z))) U (Y.box Z V W) := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,z,hz,rfl⟩ := mem_box_iff_exists.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_box_iff_exists.mp hb
    rw [plusAssoc_zip]
    exact zip_mem_box_of_mem _ _ hx (zip_mem_box_of_mem _ _ hy hz)
  · intro a ha
    obtain ⟨x,hx,b,hb,rfl⟩ := mem_box_iff_exists.mp ha
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_box_iff_exists.mp hb
    exact ⟨_, zip_mem_box_of_mem _ _ (zip_mem_box_of_mem _ _ hx hy) hz, plusAssoc_zip ..⟩

@[simp] theorem comap_plusAssoc_box (U V W : C.Cut) :
    (X.plusAssoc Y Z).comap (X.box ((HasPlus.plus (Y)  (Z))) U (Y.box Z V W)) =
      ((HasPlus.plus (X)  (Y))).box Z (X.box Y U V) W := by
  rw [← map_plusAssoc_box, comap_map_of_le]
  · rw [(iso_plusAssoc ..).mono.ker]; exact bot_le
  · exact box_le_full ..

end Ob

namespace Arr.On

variable {X Y Z X' Y' Z' : C.Ob} {f g h : C.Arr}

theorem plusSwap_nat (hf : (Arr.On (f)  (X)  (X'))) (hg : (Arr.On (g)  (Y)  (Y'))) :
    (Arr.comp (X'.plusSwap Y')  (((HasPlus.plus (f)  (g))))) = (Arr.comp (((HasPlus.plus (g)  (f))))  (X.plusSwap Y)) := by
  refine Arr.ext_zip (X := X) (Y := Y) (Z := (HasPlus.plus (Y')  (X'))) (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp (plusSwap X' Y') (HasPlus.plus f g)) (Eq.trans (src_plus f g) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src g)) (And.left (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus X x) (And.left (Iff.mp on_iff hg))))), Eq.trans (tgt_comp (plusSwap X' Y') (HasPlus.plus f g)) (tgt_plusSwap X' Y')⟩) (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp (HasPlus.plus g f) (plusSwap X Y)) (src_plusSwap X Y), Eq.trans (tgt_comp (HasPlus.plus g f) (plusSwap X Y)) (Eq.trans (tgt_plus g f) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt f)) (And.right (Iff.mp on_iff hg))) (congrArg (fun x => HasPlus.plus Y' x) (And.right (Iff.mp on_iff hf)))))⟩)
    (fun x _ y _ => ?_)
  rw [comp_apply, hf.plus_zip hg, plusSwap_zip, comp_apply, plusSwap_zip, hg.plus_zip hf]

theorem plusAssoc_nat
    (hf : (Arr.On (f)  (X)  (X'))) (hg : (Arr.On (g)  (Y)  (Y'))) (hh : (Arr.On (h)  (Z)  (Z'))) :
    (Arr.comp (X'.plusAssoc Y' Z')  (((HasPlus.plus (((HasPlus.plus (f)  (g))))  (h))))) = (Arr.comp (((HasPlus.plus (f)  ((HasPlus.plus (g)  (h))))))  (X.plusAssoc Y Z)) := by
  refine Arr.ext_zip (X := (HasPlus.plus (X)  (Y))) (Y := Z) (Z := (HasPlus.plus (X')  ((HasPlus.plus (Y')  (Z')))))
    (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp (plusAssoc X' Y' Z') (HasPlus.plus (HasPlus.plus f g) h)) (Eq.trans (src_plus (HasPlus.plus f g) h) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src h)) (Eq.trans (src_plus f g) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src g)) (And.left (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus X x) (And.left (Iff.mp on_iff hg)))))) (congrArg (fun x => HasPlus.plus (HasPlus.plus X Y) x) (And.left (Iff.mp on_iff hh))))), Eq.trans (tgt_comp (plusAssoc X' Y' Z') (HasPlus.plus (HasPlus.plus f g) h)) (tgt_plusAssoc X' Y' Z')⟩) (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp (HasPlus.plus f (HasPlus.plus g h)) (plusAssoc X Y Z)) (src_plusAssoc X Y Z), Eq.trans (tgt_comp (HasPlus.plus f (HasPlus.plus g h)) (plusAssoc X Y Z)) (Eq.trans (tgt_plus f (HasPlus.plus g h)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt (HasPlus.plus g h))) (And.right (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus X' x) (Eq.trans (tgt_plus g h) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt h)) (And.right (Iff.mp on_iff hg))) (congrArg (fun x => HasPlus.plus Y' x) (And.right (Iff.mp on_iff hh))))))))⟩) (fun a ha z _ => ?_)
  obtain ⟨x,-,y,-,rfl⟩ := exists_zip ha
  rw [comp_apply, (hf.plus hg).plus_zip hh, hf.plus_zip hg, plusAssoc_zip, comp_apply,
    plusAssoc_zip, hf.plus_zip (hg.plus hh), hg.plus_zip hh]

theorem plusSwap_pair (hf : (Arr.On (f)  (Z)  (X))) (hg : (Arr.On (g)  (Z)  (Y))) :
    (Arr.comp (X.plusSwap Y)  (f.pair g)) = g.pair f := by
  refine Arr.ext (by exact Eq.trans (Eq.trans (src_comp (plusSwap X Y) (Arr.pair f g)) (Eq.trans (src_pair f g) (And.left (Iff.mp on_iff hf)))) (Eq.symm (Eq.trans (src_pair g f) (And.left (Iff.mp on_iff hg))))) (by exact Eq.trans (Eq.trans (tgt_comp (plusSwap X Y) (Arr.pair f g)) (tgt_plusSwap X Y)) (Eq.symm (Eq.trans (tgt_pair g f) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt f)) (And.right (Iff.mp on_iff hg))) (congrArg (fun x => HasPlus.plus Y x) (And.right (Iff.mp on_iff hf))))))) (fun z => ?_)
  rw [comp_apply, hf.pair_apply hg, plusSwap_zip, hg.pair_apply hf]

theorem plusAssoc_pair (hf : (Arr.On (f)  (X')  (X))) (hg : (Arr.On (g)  (X')  (Y))) (hh : (Arr.On (h)  (X')  (Z))) :
    (Arr.comp (X.plusAssoc Y Z)  ((f.pair g).pair h)) = f.pair (g.pair h) := by
  refine Arr.ext (by exact Eq.trans (Eq.trans (src_comp (plusAssoc X Y Z) (Arr.pair (Arr.pair f g) h)) (Eq.trans (src_pair (Arr.pair f g) h) (Eq.trans (src_pair f g) (And.left (Iff.mp on_iff hf))))) (Eq.symm (Eq.trans (src_pair f (Arr.pair g h)) (And.left (Iff.mp on_iff hf))))) (by exact Eq.trans (Eq.trans (tgt_comp (plusAssoc X Y Z) (Arr.pair (Arr.pair f g) h)) (tgt_plusAssoc X Y Z)) (Eq.symm (Eq.trans (tgt_pair f (Arr.pair g h)) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt (Arr.pair g h))) (And.right (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus X x) (Eq.trans (tgt_pair g h) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt h)) (And.right (Iff.mp on_iff hg))) (congrArg (fun x => HasPlus.plus Y x) (And.right (Iff.mp on_iff hh)))))))))) (fun w => ?_)
  rw [comp_apply, (hf.pair hg).pair_apply hh, hf.pair_apply hg, plusAssoc_zip,
    hf.pair_apply (hg.pair hh), hg.pair_apply hh]

theorem copair_plusSwap (hf : (Arr.On (f)  (X)  (Z))) (hg : (Arr.On (g)  (Y)  (Z))) :
    (Arr.comp (f.copair g)  (Y.plusSwap X)) = g.copair f := by
  refine Arr.ext_zip (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp (Arr.copair f g) (plusSwap Y X)) (src_plusSwap Y X), Eq.trans (tgt_comp (Arr.copair f g) (plusSwap Y X)) (Eq.trans (tgt_copair f g) (And.right (Iff.mp on_iff hf)))⟩) (hg.copair hf) (fun y _ x _ => ?_)
  (focus (rewrite [comp_apply, plusSwap_zip, copair_zip, copair_zip, add_comm]; rotate_left; exact And.left (Iff.mp on_iff hg); exact And.left (Iff.mp on_iff hf); exact Eq.trans (And.right (Iff.mp on_iff hg)) (Eq.symm (And.right (Iff.mp on_iff hf))); exact And.left (Iff.mp on_iff hf); exact And.left (Iff.mp on_iff hg); exact Eq.trans (And.right (Iff.mp on_iff hf)) (Eq.symm (And.right (Iff.mp on_iff hg))); with_reducible rfl))

theorem copair_plusAssoc (hf : (Arr.On (f)  (X)  (X'))) (hg : (Arr.On (g)  (Y)  (X'))) (hh : (Arr.On (h)  (Z)  (X'))) :
    (Arr.comp (f.copair (g.copair h))  (X.plusAssoc Y Z)) = (f.copair g).copair h := by
  refine Arr.ext_zip (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp (Arr.copair f (Arr.copair g h)) (plusAssoc X Y Z)) (src_plusAssoc X Y Z), Eq.trans (tgt_comp (Arr.copair f (Arr.copair g h)) (plusAssoc X Y Z)) (Eq.trans (tgt_copair f (Arr.copair g h)) (And.right (Iff.mp on_iff hf)))⟩) ((hf.copair hg).copair hh) (fun a ha z _ => ?_)
  obtain ⟨x,-,y,-,rfl⟩ := exists_zip ha
  (focus (rewrite [comp_apply, plusAssoc_zip, copair_zip, copair_zip, copair_zip, copair_zip, add_assoc]; rotate_left; exact And.left (Iff.mp on_iff hf); exact And.left (Iff.mp on_iff hg); exact Eq.trans (And.right (Iff.mp on_iff hf)) (Eq.symm (And.right (Iff.mp on_iff hg))); exact Eq.trans (src_copair f g) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src g)) (And.left (Iff.mp on_iff hf))) (congrArg (fun x => HasPlus.plus X x) (And.left (Iff.mp on_iff hg)))); exact And.left (Iff.mp on_iff hh); exact Eq.trans (Eq.trans (tgt_copair f g) (And.right (Iff.mp on_iff hf))) (Eq.symm (And.right (Iff.mp on_iff hh))); exact And.left (Iff.mp on_iff hg); exact And.left (Iff.mp on_iff hh); exact Eq.trans (And.right (Iff.mp on_iff hg)) (Eq.symm (And.right (Iff.mp on_iff hh))); exact And.left (Iff.mp on_iff hf); exact Eq.trans (src_copair g h) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src h)) (And.left (Iff.mp on_iff hg))) (congrArg (fun x => HasPlus.plus Y x) (And.left (Iff.mp on_iff hh)))); exact Eq.trans (And.right (Iff.mp on_iff hf)) (Eq.symm (Eq.trans (tgt_copair g h) (And.right (Iff.mp on_iff hg)))); with_reducible rfl))

theorem map_plusSwap_graph (hf : (Arr.On (f)  (X)  (Y))) (hi : f.Iso) :
    (X.plusSwap Y).map f.graph = f.inv.graph := by
  obtain ⟨rfl, rfl⟩ := hf
  have e : f.pair f.src.id = (Arr.comp (f.tgt.id.pair f.inv)  (f)) := by
    (focus (rewrite [pair_comp, id_comp, hi.inv_comp]; rotate_left; exact Eq.refl (Arr.tgt f); exact Eq.trans (src_id (Arr.tgt f)) (Eq.symm (src_inv f)); with_reducible rfl))
  have hid : (Arr.On (f.src.id)  (f.src)  (f.src)) := by exact Iff.mpr on_iff ⟨src_id (Arr.src f), tgt_id (Arr.src f)⟩
  rw [graph, ← im_comp, plusSwap_pair hid (on_self f), e, im_comp,
    hi.epi.im, map_full (by exact Eq.trans (src_pair (Ob.id (Arr.tgt f)) (inv f)) (src_id (Arr.tgt f))), graph, src_inv]

end Arr.On
end Conjectures.Bsd.SeedC03.Sheet
end
-- C03.Coh.Rational
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr} {X Y : W.G.Cut}

omit [W.Strict] in
theorem Integral.map_supermod (h : W.Integral A B f) (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) := by
  rw [← h.eta_lift]
  exact W.map_supermod (by exact Iff.mpr Arr.on_iff ⟨src_lift W A B f, tgt_lift W A B f⟩) x y

namespace Rational

private theorem plusSwap' (a : W.Bundle A) (b : W.Bundle B) :
    W.Isom ((HasPlus.plus (A)  (B))) ((HasPlus.plus (B)  (A))) ((W.η.ob A).plusSwap (W.η.ob B)) :=
  W.isom (a.plus b) (by exact Iff.mpr Arr.on_iff ⟨Ob.src_plusSwap A B, Ob.tgt_plusSwap A B⟩) (A.iso_plusSwap B)
    (by (focus (rewrite [Ob.plusSwap, Ob.plusSwap, W.η.arr_pairT, W.η.arr_fstT, W.η.arr_sndT]; rotate_left; exact Eq.trans (Ob.src_snd A B) (Eq.symm (Ob.src_fst A B)); with_reducible rfl)))

variable (h : W.Rational A B f)
include h

theorem inv (i : f.Iso) : W.Rational B A f.inv := by
  have on := h.on
  refine ⟨h.right,h.left,by exact Iff.mpr Arr.on_iff ⟨Eq.trans (Arr.src_inv f) (And.right (Iff.mp Arr.on_iff on)), Eq.trans (Arr.tgt_inv f) (And.left (Iff.mp Arr.on_iff on))⟩, ?_⟩
  rw [← on.map_plusSwap_graph i]
  exact (plusSwap' h.left h.right).reg_map h.graph

theorem deg_graph_inv (i : f.Iso) :
    W.deg ((HasPlus.plus (B)  (A))) f.inv.graph = W.deg ((HasPlus.plus (A)  (B))) f.graph := by
  rw [← h.on.map_plusSwap_graph i, (plusSwap' h.left h.right).deg_map h.graph]

theorem pole_inv (i : f.Iso) :
    W.pole B A f.inv = W.pole A B f + (W.d B - W.d A) := by
  rw [pole, pole, h.deg_graph_inv i]
  ring

theorem d_domain_inv (i : f.Iso) :
    W.d (W.domain B A f.inv) = W.d (W.domain A B f) := by
  have e := h.pole_inv i
  rw [(h.inv i).pole_eq, h.pole_eq] at e
  linarith

theorem isom_domain (i : f.Iso) :
    W.Isom (W.domain A B f) (W.domain B A f.inv) f := by
  apply Integral.isom _ i (h.d_domain_inv i).le
  rw [← (h.inv i).integral_comp_iff h.integral, i.inv_comp, h.integral.on.src]
  exact h.below.toIntegral

theorem reg_map (x : W.Reg A X) : W.Reg B (f.map X) :=
  h.integral.reg_map (h.below.reg_iff.mpr x)

theorem reg_comap (y : W.Reg B Y) : W.Reg A (f.comap Y) :=
  h.below.reg_iff.mp (h.integral.reg_comap y)

theorem reg_im : W.Reg B f.im := by
  rw [← Arr.map_full h.on.src]
  exact h.reg_map h.left.reg_full

theorem reg_ker : W.Reg A f.ker :=
  h.reg_comap h.right.reg_bot

theorem map_supermod (x : W.Reg A X) (y : W.Reg B Y) :
    W.deg A X + W.deg B Y ≤
      W.deg A (X ⊓ f.comap Y) + W.deg B (Y ⊔ f.map X) + W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  rw [h.pole_eq]
  linarith [h.integral.map_supermod x' y, h.below.deg_diff_le x',
    h.below.deg_le (x'.inf (h.integral.reg_comap y))]

theorem le_deg_map (m : f.Mono) (x : W.Reg A X) :
    W.deg A X ≤ W.deg B (f.map X) + W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  rw [h.pole_eq]
  linarith [h.below.deg_diff_le x', h.integral.le_deg_map m x']

theorem deg_ker_im :
    W.d A ≤ W.deg A f.ker + W.deg B f.im + W.pole A B f := by
  have := h.map_supermod h.left.reg_full h.right.reg_bot
  rwa [W.deg_full, h.right.deg_bot, add_zero, bot_sup_eq, Arr.map_full h.on.src,
    ← Arr.ker, inf_eq_right.mpr h.reg_ker.le] at this

theorem d_le (i : f.Iso) : W.d A ≤ W.d B + W.pole A B f := by
  linarith [(h.inv i).pole_nonneg, h.pole_inv i]

section
variable (x : W.Reg A X) (y : W.Reg B Y) (le : f.map X ≤ Y)
include x y le

theorem subMap : W.Rational (W.pre A X) (W.pre B Y) (f.subMap X Y) :=
  (h.below.pre (h.below.reg_iff.mpr x)).rational
    (h.integral.subMap (h.below.reg_iff.mpr x) y le)

theorem quotMap : W.Rational (W.post A X) (W.post B Y) (f.quotMap X Y) :=
  (h.below.post (h.below.reg_iff.mpr x)).rational
    (h.integral.quotMap (h.below.reg_iff.mpr x) y le)

theorem pole_pre_post :
    W.pole (W.pre A X) (W.pre B Y) (f.subMap X Y) +
      W.pole (W.post A X) (W.post B Y) (f.quotMap X Y) ≤ W.pole A B f := by
  have x' := h.below.reg_iff.mpr x
  have l := (h.below.pre x').pole_le (h.integral.subMap x' y le)
  have r := (h.below.post x').pole_le (h.integral.quotMap x' y le)
  refine (add_le_add l r).trans_eq ?_
  rw [h.pole_eq, x.d_pre, x.d_post, x'.d_pre, x'.d_post]
  ring

theorem pole_subMap :
    W.pole (W.pre A X) (W.pre B Y) (f.subMap X Y) ≤ W.pole A B f :=
  le_trans (le_add_of_nonneg_right (h.quotMap x y le).pole_nonneg)
    (h.pole_pre_post x y le)

theorem pole_quotMap :
    W.pole (W.post A X) (W.post B Y) (f.quotMap X Y) ≤ W.pole A B f :=
  le_trans (le_add_of_nonneg_left (h.subMap x y le).pole_nonneg)
    (h.pole_pre_post x y le)
end

theorem pole_precomp_epi (k : W.Integral C A g) (e : (W.lift C A g).Epi) :
    W.pole C B ((Arr.comp (f)  (g))) = W.pole A B f := by
  rw [h.pole_precomp k, e.im, W.tgt_lift, Charge.gap,
    inf_eq_right.mpr h.below.fullCut.le, W.charge_full, h.below.charge_im, h.pole_eq]

theorem pole_postcomp_le (k : W.Integral B C g) :
    W.pole A C ((Arr.comp (g)  (f))) ≤ W.pole A B f := by
  simpa only [k.pole_zero, zero_add] using k.rational.pole_comp h

theorem below_domain_postcomp (k : W.Integral B C g) :
    W.Below (W.domain A B f) (W.domain A C ((Arr.comp (g)  (f)))) :=
  h.below.below_domain (k.comp h.integral)

theorem domain_postcomp (k : W.Integral B C g) (m : g.Mono)
    (s : W.Saturated C (W.lift B C g).im) :
    W.domain A C ((Arr.comp (g)  (f))) = W.domain A B f := by
  refine Eq.symm ((h.below_domain_postcomp k).antisymm ?_)
  have r := k.rational.comp h
  rw [← h.integral_iff r.below,
    ← W.integral_cancel_mono k.right (W.lift_on _ _ g) (k.mono_lift.mpr m) s h.on.tgt,
    k.eta_lift]
  exact r.integral

theorem pole_postcomp (k : W.Integral B C g) (m : g.Mono)
    (s : W.Saturated C (W.lift B C g).im) :
    W.pole A C ((Arr.comp (g)  (f))) = W.pole A B f := by
  rw [(k.rational.comp h).pole_eq, h.domain_postcomp k m s, h.pole_eq]

theorem pole_postcomp_isom (k : W.Isom B C g) :
    W.pole A C ((Arr.comp (g)  (f))) = W.pole A B f := by
  apply h.pole_postcomp k.toIntegral k.iso.mono
  rw [k.iso_lift.epi.im, W.tgt_lift]
  exact W.saturated_full C

section
variable (k : W.Rational C D g)
include k

theorem plus : W.Rational ((HasPlus.plus (A)  (C))) ((HasPlus.plus (B)  (D))) ((HasPlus.plus (f)  (g))) :=
  (h.below.plus k.below).rational (h.integral.plus k.integral)

theorem domain_plus :
    W.domain ((HasPlus.plus (A)  (C))) ((HasPlus.plus (B)  (D))) ((HasPlus.plus (f)  (g))) = (HasPlus.plus (W.domain A B f)  (W.domain C D g)) := by
  refine Below.antisymm ?_
    ((h.below.plus k.below).below_domain (h.integral.plus k.integral))
  have hf := h.on
  have hg := k.on
  have r := h.plus k
  have l₁ := (W.integral_fst h.right k.right).comp r.integral
  have l₂ := (W.integral_snd h.right k.right).comp r.integral
  (focus (rewrite [Arr.fst_plus, hf.src, hg.src, h.integral_comp_iff
    ((W.integral_fst h.left k.left).shrink r.below)] at l₁; rotate_left; exact And.right (Iff.mp Arr.on_iff hf); exact And.right (Iff.mp Arr.on_iff hg)))
  (focus (rewrite [Arr.snd_plus, hf.src, hg.src, k.integral_comp_iff
    ((W.integral_snd h.left k.left).shrink r.below)] at l₂; rotate_left; exact And.right (Iff.mp Arr.on_iff hf); exact And.right (Iff.mp Arr.on_iff hg)))
  constructor
  rw [r.below.eta, W.η.ob_plusT, ← Arr.pair_fst_snd_id]
  exact l₁.pair l₂

theorem pole_plus :
    W.pole ((HasPlus.plus (A)  (C))) ((HasPlus.plus (B)  (D))) ((HasPlus.plus (f)  (g))) = W.pole A B f + W.pole C D g := by
  rw [(h.plus k).pole_eq, h.domain_plus k, W.d_plus, W.d_plus, h.pole_eq, k.pole_eq]
  ring

end

theorem pair (k : W.Rational A D g) : W.Rational A ((HasPlus.plus (B)  (D))) (f.pair g) := by
  have hf := h.on
  have hg := k.on
  have i := W.integral_id h.left
  have r := (h.plus k).precomp (i.pair i)
  rwa [Arr.plus_pair (by exact Eq.trans (Ob.tgt_id (Map.ob (η W) A)) (Eq.symm (And.left (Iff.mp Arr.on_iff hf)))) (by exact Eq.trans (Ob.tgt_id (Map.ob (η W) A)) (Eq.symm (And.left (Iff.mp Arr.on_iff hg)))), Arr.comp_id hf.src, Arr.comp_id hg.src] at r

theorem pole_pair (k : W.Rational A D g) :
    W.pole A ((HasPlus.plus (B)  (D))) (f.pair g) ≤ W.pole A B f + W.pole A D g := by
  have hf := h.on
  have hg := k.on
  have i := W.integral_id h.left
  have r := (h.plus k).pole_precomp_le (i.pair i)
  rwa [Arr.plus_pair (by exact Eq.trans (Ob.tgt_id (Map.ob (η W) A)) (Eq.symm (And.left (Iff.mp Arr.on_iff hf)))) (by exact Eq.trans (Ob.tgt_id (Map.ob (η W) A)) (Eq.symm (And.left (Iff.mp Arr.on_iff hg)))), Arr.comp_id hf.src, Arr.comp_id hg.src, h.pole_plus k] at r

theorem copair (k : W.Rational C B g) : W.Rational ((HasPlus.plus (A)  (C))) B (f.copair g) :=
  (h.below.plus k.below).rational (h.integral.copair k.integral)

theorem pole_copair (k : W.Rational C B g) :
    W.pole ((HasPlus.plus (A)  (C))) B (f.copair g) ≤ W.pole A B f + W.pole C B g := by
  refine ((h.below.plus k.below).pole_le (h.integral.copair k.integral)).trans_eq ?_
  rw [h.pole_eq, k.pole_eq, W.d_plus, W.d_plus]
  ring

theorem cancel_epi (e : f.Epi) (hs : g.src = W.η.ob B) :
    W.Rational A C ((Arr.comp (g)  (f))) ↔ W.Rational B C g := by
  refine ⟨fun r => ⟨h.right,r.right,⟨hs,r.on.tgt⟩,?_⟩,fun k => k.comp h⟩
  have k := (h.pair r).reg_im
  have hf := h.on
  (focus (rewrite [Arr.graph, hs, ← Arr.map_full (show _ = W.η.ob B by exact Eq.trans (Arr.src_pair (Ob.id (Map.ob (η W) B)) g) (Ob.src_id (Map.ob (η W) B))), ← hf.tgt, ← e.im,
    ← Arr.im_comp, Arr.pair_comp, Arr.id_comp]; rotate_left; exact Eq.refl (Arr.tgt f); exact Eq.trans (Eq.trans (Ob.src_id (Arr.tgt f)) (And.right (Iff.mp Arr.on_iff hf))) (Eq.symm hs)))
  exact k

theorem cancel_mono (m : f.Mono) (ht : g.tgt = W.η.ob A) :
    W.Rational C B ((Arr.comp (f)  (g))) ↔ W.Rational C A g := by
  refine ⟨fun r => ?_, h.comp⟩
  have on : (Arr.On (g)  (W.η.ob C)  (W.η.ob A)) := ⟨r.on.src, ht⟩
  refine ⟨r.left,h.left,on,?_⟩
  have k := ((W.integral_id r.left).rational.plus h).reg_comap r.graph
  have hf := h.on
  have eq : ((HasPlus.plus ((W.η.ob C).id)  (f))).map g.graph = ((Arr.comp (f)  (g))).graph := by
    (focus (rewrite [Arr.graph, ← Arr.im_comp, Arr.plus_pair, Arr.id_comp, Arr.graph, Arr.src_comp]; rotate_left; exact Eq.trans (Ob.tgt_id (Arr.src g)) (And.left (Iff.mp Arr.on_iff on)); exact Eq.trans (Eq.trans (Ob.tgt_id (Arr.src g)) (And.left (Iff.mp Arr.on_iff on))) (Eq.symm (Ob.src_id (Map.ob (η W) C))); exact Eq.trans (And.right (Iff.mp Arr.on_iff on)) (Eq.symm (And.left (Iff.mp Arr.on_iff hf))); with_reducible rfl))
  have mm : ((HasPlus.plus ((W.η.ob C).id)  (f))).Mono := by exact Arr.Mono.plus (Arr.Iso.mono (Ob.iso_id (Map.ob (η W) C))) m
  rwa [← eq, mm.comap_map (by exact le_trans (Arr.graph_le_full g) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (HasPlus.plus (Ob.id (Map.ob (η W) C)) f))) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt g)) (And.left (Iff.mp Arr.on_iff on))) (congrArg (fun x => HasPlus.plus (Map.ob (η W) C) x) (And.right (Iff.mp Arr.on_iff on))))) (congrArg (fun x => Ob.full (HasPlus.plus (Map.ob (η W) C) (Map.ob (η W) A)) ≤ Ob.full x) (Eq.trans (Arr.src_plus (Ob.id (Map.ob (η W) C)) f) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.src f)) (Ob.src_id (Map.ob (η W) C))) (congrArg (fun x => HasPlus.plus (Map.ob (η W) C) x) (And.left (Iff.mp Arr.on_iff hf))))))) (le_refl (Ob.full (HasPlus.plus (Map.ob (η W) C) (Map.ob (η W) A))))))] at k

end Rational
end Conjectures.Bsd.SeedC03.Coh
end
-- C03.Coh.Roof
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}
variable [W.Strict]

@[simp] theorem roof_tgt (A) : (W.roof A).tgt = A := Strict.roof_tgt A

theorem roof_on (A) : (Arr.On (W.roof A)  ((W.roof A).src)  (A)) := by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.refl (Arr.src (roof W A)), roof_tgt W A⟩))

theorem roof_src (A) : W.Bundle (W.roof A).src := Strict.roof_src A

theorem roof_epi (A) : (W.roof A).Epi := Strict.roof_epi A

theorem roof_id (h : W.Bundle A) : W.roof A = A.id := Strict.roof_id h

theorem rename {i : W.G.Arr} (hf : (Arr.On (f)  (A)  (B)))
    (e : f.Epi) (a : W.Bundle A) (h : i.Iso) (s : i.src = W.η.ob B) :
    ∃ g : W.C.Arr, g.src = B ∧ g.Iso ∧ W.η.arr g = i ∧
      (¬ W.Bundle B → (Arr.comp (g)  (f)) = W.roof g.tgt) := by
  obtain ⟨rfl,rfl⟩ := hf
  exact Strict.rename e a h s

theorem compare (hf : (Arr.On (f)  (A)  (B))) (i : f.Iso) (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → (Arr.comp (f)  (W.roof A)) = W.roof B) :
    f = A.id := by
  obtain ⟨rfl,rfl⟩ := hf
  exact Strict.compare i e sq

theorem compare_ob (hf : (Arr.On (f)  (A)  (B))) (i : f.Iso) (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → (Arr.comp (f)  (W.roof A)) = W.roof B) :
    A = B := by
  rw [← hf.tgt, W.compare hf i e sq, Ob.tgt_id]

theorem roof_mul (h : ¬ W.Bundle (A * B)) :
    W.roof (A * B) = W.roof A * W.roof B := Strict.roof_mul h

theorem roof_plus (A B) : W.roof ((HasPlus.plus (A)  (B))) = (HasPlus.plus (W.roof A)  (W.roof B)) :=
  Strict.roof_plus A B

theorem roof_tag (A : W.C.Ob) (r : ℝ) :
    (W.roof (A.tag r)).src = (W.roof A).src.tag r ∧
      (Arr.comp (W.roof (A.tag r))  ((W.roof A).src.enter r)) = (Arr.comp (A.enter r)  (W.roof A)) :=
  Strict.roof_tag A r

theorem roof_quot (u : U ≤ A.full) (h : ¬ W.Bundle (A.quot U)) :
    W.roof (A.quot U) = (Arr.comp (A.proj U)  (W.roof A)) :=
  Strict.roof_quot u h

theorem roof_sub (u : U ≤ A.full) (h : ¬ W.Bundle (A.sub U)) :
    (Arr.comp (A.incl U)  (W.roof (A.sub U))) = (Arr.comp (W.roof A)  ((W.roof A).src.incl ((W.roof A).comap U))) :=
  Strict.roof_sub u h

theorem roof_sub_src (u : U ≤ A.full) (h : ¬ W.Bundle (A.sub U)) :
    (W.roof (A.sub U)).src = (W.roof A).src.sub ((W.roof A).comap U) := by
  simpa using congrArg Arr.src (W.roof_sub u h)

theorem roof_detect (s : (W.roof A).src = (W.roof B).src)
    (k : (W.roof A).ker = (W.roof B).ker)
    (e : W.η.arr (W.roof A) = W.η.arr (W.roof B)) : A = B := by
  have i := Arr.iso_outOf (W.roof_epi _) (W.roof_epi _) s.symm k.symm
  have sq := Arr.outOf_comp (W.roof_epi _) s.symm k.le
  apply W.compare_ob (by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Arr.src_outOf (roof W B) (roof W A)) (roof_tgt W A), Eq.trans (Arr.tgt_outOf (roof W B) (roof W A)) (roof_tgt W B)⟩))) i _ (fun _ => sq)
  apply (W.η.epi_arrT (W.roof_epi A)).cancel (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η W) (roof W A)) (congrArg (fun x => (η W).5 x) (roof_tgt W A))) (Eq.symm (Eq.trans (Map.src_arr (η W) (Arr.outOf (roof W B) (roof W A))) (congrArg (fun x => (η W).5 x) (Eq.trans (Arr.src_outOf (roof W B) (roof W A)) (roof_tgt W A)))))))) (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η W) (roof W A)) (congrArg (fun x => (η W).5 x) (roof_tgt W A))) (Eq.symm (Ob.src_id (Map.ob (η W) A))))))
  (focus (rewrite [← W.η.arr_compT, sq, Arr.id_comp, e]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Map.tgt_arr (η W) (roof W A)) (congrArg (fun x => (η W).5 x) (roof_tgt W A)))); (focus (rename_i auxH0; exact Eq.trans (roof_tgt W A) (Eq.symm (Eq.trans (Arr.src_outOf (roof W B) (roof W A)) (roof_tgt W A))))); with_reducible rfl))

theorem proj_eq_roof (e : W.η.arr ((W.roof A).src.proj (W.roof A).ker) =
    W.η.arr (W.roof A)) :
    (W.roof A).src.proj (W.roof A).ker = W.roof A := by
  have eq := Ob.ker_proj (W.roof A).ker_le_full
  have iso := Arr.iso_outOf (Ob.epi_proj _ _) (W.roof_epi A) (by (focus (rename_i auxH0; exact Ob.src_proj (Arr.src (roof W A)) (Arr.ker (roof W A))))) eq
  have sq := Arr.outOf_comp (W.roof_epi A) (by (focus (rename_i auxH0; exact Ob.src_proj (Arr.src (roof W A)) (Arr.ker (roof W A))))) eq.ge
  let B := (W.roof A).src.quot (W.roof A).ker
  have on : (Arr.On (((W.roof A).src.proj (W.roof A).ker).outOf (W.roof A))  (A)  (B)) := by
    unfold B; (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Arr.src_outOf (Ob.proj (Arr.src (roof W A)) (Arr.ker (roof W A))) (roof W A)) (roof_tgt W A), Eq.trans (Arr.tgt_outOf (Ob.proj (Arr.src (roof W A)) (Arr.ker (roof W A))) (roof W A)) (Ob.tgt_proj (Arr.src (roof W A)) (Arr.ker (roof W A)))⟩))
  rw [W.compare on iso, Arr.id_comp (by (focus (rename_i auxH0; exact roof_tgt W A)))] at sq
  · exact sq.symm
  · apply (W.η.epi_arrT (W.roof_epi A)).cancel (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η W) (roof W A)) (congrArg (fun x => (η W).5 x) (roof_tgt W A))) (Eq.symm (Eq.trans (Map.src_arr (η W) (Arr.outOf (Ob.proj (Arr.src (roof W A)) (Arr.ker (roof W A))) (roof W A))) (congrArg (fun x => (η W).5 x) (Eq.trans (Arr.src_outOf (Ob.proj (Arr.src (roof W A)) (Arr.ker (roof W A))) (roof W A)) (roof_tgt W A)))))))) (by (focus (rename_i auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η W) (roof W A)) (congrArg (fun x => (η W).5 x) (roof_tgt W A))) (Eq.symm (Ob.src_id (Map.ob (η W) A))))))
    (focus (rewrite [← W.η.arr_compT, sq, Arr.id_comp, e]; rotate_left; (focus (rename_i auxH0; exact Eq.trans (Map.tgt_arr (η W) (roof W A)) (congrArg (fun x => (η W).5 x) (roof_tgt W A)))); (focus (rename_i auxH0; exact Eq.trans (roof_tgt W A) (Eq.symm (Eq.trans (Arr.src_outOf (Ob.proj (Arr.src (roof W A)) (Arr.ker (roof W A))) (roof W A)) (roof_tgt W A))))); with_reducible rfl))
  · intro n
    have nb := (W.bundle_iso on iso).not.mp n
    (focus (rewrite [sq, show B = (W.roof A).src.quot (W.roof A).ker from rfl,
      W.roof_quot (W.roof A).ker_le_full nb, W.roof_id (W.roof_src A), Arr.comp_id]; rotate_left; (focus (rename_i auxH0; exact Ob.src_proj (Arr.src (roof W A)) (Arr.ker (roof W A)))); with_reducible rfl))

namespace Tor
variable {W}

omit [W.Strict] in
theorem eta_arr_zero (h : W.Tor A) (t : f.tgt = A) :
    W.η.arr f = (W.η.ob f.src).zero 0 := by
  rw [← h.eta]
  (focus (rewrite [Arr.eq_zero_iff_im]; rotate_left; exact Iff.mpr Arr.on_iff ⟨Map.src_arr (η W) f, Eq.trans (Map.tgt_arr (η W) f) (congrArg (fun x => (η W).5 x) t)⟩))
  have := (W.η.arr f).im_le_full
  rwa [W.η.tgt_arr, t, h.eta, Ob.full_zero, le_bot_iff] at this

theorem proj_roof (h : W.Tor A) :
    (W.roof A).src.proj (W.roof A).ker = W.roof A := by
  have i := Arr.iso_outOf (Ob.epi_proj _ _) (W.roof_epi A)
    (by (focus (rename_i auxH0; exact Ob.src_proj (Arr.src (roof W A)) (Arr.ker (roof W A))))) (Ob.ker_proj (W.roof A).ker_le_full)
  have b : W.Tor ((W.roof A).src.quot (W.roof A).ker) :=
    h.of_epi (by (focus (rename_i auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Arr.src_outOf (Ob.proj (Arr.src (roof W A)) (Arr.ker (roof W A))) (roof W A)) (roof_tgt W A), Eq.trans (Arr.tgt_outOf (Ob.proj (Arr.src (roof W A)) (Arr.ker (roof W A))) (roof W A)) (Ob.tgt_proj (Arr.src (roof W A)) (Arr.ker (roof W A)))⟩))) i.epi
  apply W.proj_eq_roof
  rw [b.eta_arr_zero (Ob.tgt_proj ..), h.eta_arr_zero (W.roof_tgt A), Ob.src_proj]

theorem quot_roof (h : W.Tor A) :
    (W.roof A).src.quot (W.roof A).ker = A := by
  simpa using congrArg Arr.tgt h.proj_roof

end Tor

end Conjectures.Bsd.SeedC03.Coh
end
