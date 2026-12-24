import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step11

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
-- C03.Envelope.Realization
section
namespace Conjectures.Bsd.SeedC03
open Sheet Sheet.Arr Sheet.Ob

namespace Coh

variable (W : Coh) {A B : W.C.Ob} {f : W.C.Arr}

theorem saturated_im_iff (hf : (Arr.On (f)  (A)  (B))) (b : W.Bundle B) :
    W.Saturated B f.im ↔
    W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im = W.d A := by
  have e := W.η.cut_imT f
  rw [(b.saturated_ker hf).deg_eq (W.η.cut_kerT f)]
  have add : W.charge f.ker + W.charge f.im = W.d A := by
    rw [add_comm, ← hf.src]
    exact W.charge.arr_add_ker f
  rw [← add, add_right_inj]
  refine ⟨fun h => h.deg_eq e, fun h => ?_⟩
  have q : W.Reg B (W.η.arr f).im := ⟨⟨b, by exact le_trans (im_le_full (Map.arr (η W) f)) (Eq.mpr (congrArg (fun x => full x ≤ full (Map.ob (η W) B)) (Eq.trans (Map.tgt_arr (η W) f) (congrArg (fun x => (η W).5 x) (And.right (Iff.mp on_iff hf))))) (le_refl (full ((η W).5 B))))⟩, f.im, by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full B) (And.right (Iff.mp on_iff hf))) (le_refl (full B))), e⟩
  rw [← W.sat_eq_of_le (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full B) (And.right (Iff.mp on_iff hf))) (le_refl (full B)))) e h.le]; exact q.saturated

end Coh
end Conjectures.Bsd.SeedC03
end
-- C03.Coh.IntMul
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob

variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}

namespace Integral

private theorem mul_both (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A*C) (B*D) (f * g) ∧
      W.lift (A*C) (B*D) (f * g) = (W.lift A B f) * (W.lift C D g) := by
  apply W.integral_and_lift (h.left.mul k.left) (h.right.mul k.right) (by exact Iff.mpr on_iff ⟨Eq.trans (src_mul (Coh.lift W A B f) (Coh.lift W C D g)) (Eq.trans (congrArg (fun x => x * src (Coh.lift W C D g)) (src_lift W A B f)) (congrArg (fun x => A * x) (src_lift W C D g))), Eq.trans (tgt_mul (Coh.lift W A B f) (Coh.lift W C D g)) (Eq.trans (congrArg (fun x => x * tgt (Coh.lift W C D g)) (tgt_lift W A B f)) (congrArg (fun x => B * x) (tgt_lift W C D g)))⟩)
  (focus (rewrite [W.η.arr_mul, h.eta_lift, k.eta_lift]; rotate_left; exact Map.dom_all (η W) (src (Coh.lift W A B f)); exact Map.dom_all (η W) (tgt (Coh.lift W A B f)); exact Map.dom_all (η W) (src (Coh.lift W C D g)); exact Map.dom_all (η W) (tgt (Coh.lift W C D g)); with_reducible rfl))

theorem mul (h : W.Integral A B f) (k : W.Integral C D g) :
    W.Integral (A*C) (B*D) (f * g) :=
  (mul_both h k).1

theorem lift_mul (h : W.Integral A B f) (k : W.Integral C D g) :
    W.lift (A*C) (B*D) (f * g) = (W.lift A B f) * (W.lift C D g) :=
  (mul_both h k).2

end Integral

theorem Isom.mul (h : W.Isom A B f) (k : W.Isom C D g) :
    W.Isom (A*C) (B*D) (f*g) := by
  refine ⟨h.toIntegral.mul k.toIntegral, ?_⟩
  rw [h.lift_mul k.toIntegral]
  exact h.iso_lift.mul k.iso_lift

theorem Below.mul (h : W.Below A B) (k : W.Below C D) : W.Below (A*C) (B*D) := by
  refine ⟨?_⟩
  (focus (rewrite [W.η.ob_mul, id_mul]; rotate_left; exact Map.dom_all (η W) A; exact Map.dom_all (η W) C))
  exact h.toIntegral.mul k.toIntegral

theorem Below.incl_mul (h : W.Below A B) (k : W.Below C D) :
    W.incl (A*C) (B*D) = W.incl A B * W.incl C D := by
  (focus (rewrite [incl, W.η.ob_mul, id_mul]; rotate_left; exact Map.dom_all (η W) A; exact Map.dom_all (η W) C))
  exact h.lift_mul k.toIntegral

variable (W)

theorem isom_swap (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Isom (A*B) (B*A) ((W.η.ob A).swap (W.η.ob B)) :=
  W.isom (ha.mul hb) (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨src_swap A B, tgt_swap A B⟩))) (iso_swap A B) (by (focus (rewrite [W.η.arr_swap]; rotate_left; exact Map.dom_all (η W) A; exact Map.dom_all (η W) B; with_reducible rfl)))

theorem lift_swap (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift (A*B) (B*A) ((W.η.ob A).swap (W.η.ob B)) = A.swap B :=
  W.lift_eq (ha.mul hb) (hb.mul ha) (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨src_swap A B, tgt_swap A B⟩))) (by (focus (rewrite [W.η.arr_swap]; rotate_left; exact Map.dom_all (η W) A; exact Map.dom_all (η W) B; with_reducible rfl)))

@[simp] theorem bundle_tag (r) :
    W.Bundle (A.tag r) ↔ W.Bundle A :=
  (W.bundle_iso (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨src_enter A r, tgt_enter A r⟩))) (iso_enter A r)).symm

theorem isom_enter (ha : W.Bundle A) (r) :
    W.Isom A (A.tag r) ((W.η.ob A).enter r) :=
  W.isom ha (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨src_enter A r, tgt_enter A r⟩))) (iso_enter A r) (by (focus (rewrite [W.η.arr_enter]; rotate_left; exact Map.dom_all (η W) A; with_reducible rfl)))

theorem lift_enter (ha : W.Bundle A) (r) :
    W.lift A (A.tag r) ((W.η.ob A).enter r) = A.enter r :=
  W.lift_eq ha ((W.bundle_tag r).mpr ha) (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨src_enter A r, tgt_enter A r⟩))) (by (focus (rewrite [W.η.arr_enter]; rotate_left; exact Map.dom_all (η W) A; with_reducible rfl)))

variable {W}

theorem Bundle.tag (h : W.Bundle A) (r) : W.Bundle (A.tag r) :=
  (W.bundle_tag r).mpr h

theorem Below.tag (h : W.Below A B) (r) : W.Below (A.tag r) (B.tag r) := by
  refine ((W.isom_enter h.left r).below_congr ?_).mp h
  rw [h.eta]
  exact W.isom_enter h.right r

theorem Below.tag_incl (h : W.Below A B) (r) :
    (Arr.comp (W.incl (A.tag r) (B.tag r))  (A.enter r)) = (Arr.comp (B.enter r)  (W.incl A B)) := by
  apply (h.right.tag r).ext (A := A) (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_comp (incl W (Ob.tag A r) (Ob.tag B r)) (enter A r)) (src_enter A r), Eq.trans (tgt_comp (incl W (Ob.tag A r) (Ob.tag B r)) (enter A r)) (tgt_incl_bundle W (Ob.tag A r) (Ob.tag B r))⟩))) (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨Eq.trans (src_comp (enter B r) (incl W A B)) (src_incl_bundle W A B), Eq.trans (tgt_comp (enter B r) (incl W A B)) (tgt_enter B r)⟩)))
  (focus (rewrite [W.η.arr_compT, W.η.arr_compT, (h.tag r).eta_incl, h.eta_incl,
    id_comp, W.η.arr_enter, W.η.arr_enter, h.eta, comp_id]; rotate_left; exact src_enter (Map.ob (η W) B) r; exact Map.dom_all (η W) B; exact Map.dom_all (η W) A; (focus (rename_i auxH0; exact Eq.trans (Eq.trans (Map.tgt_arr (η W) (enter A r)) (Eq.trans (congrArg (fun x => (η W).5 x) (tgt_enter A r)) (Map.ob_tag (η W) (Map.dom_all (η W) A) r))) (Eq.symm (Map.ob_tag (η W) (Map.dom_all (η W) A) r)))); (focus (rename_i auxH0; exact Eq.trans (tgt_incl_bundle W A B) (Eq.symm (src_enter B r)))); (focus (rename_i auxH0; exact Eq.trans (tgt_enter A r) (Eq.symm (src_incl_bundle W (Ob.tag A r) (Ob.tag B r))))); with_reducible rfl))

theorem Bundle.apart (ha : W.Bundle A) (hb : W.Bundle B)
    (h : (W.η.ob A).Apart (W.η.ob B)) : A.Apart B := by
  have i := W.isom_swap ha hb
  (focus (rewrite [h.swap, ← W.η.ob_mul] at i; rotate_left; exact Map.dom_all (η W) A; exact Map.dom_all (η W) B))
  (focus (rewrite [Ob.Apart, ← W.lift_swap ha hb, h.swap, ← W.η.ob_mul, ← i.eq]; rotate_left; exact Map.dom_all (η W) A; exact Map.dom_all (η W) B))
  exact W.lift_id (ha.mul hb)

end Conjectures.Bsd.SeedC03.Coh
end
-- Cat.Maps.Exact
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr

variable {C D : Sheet} (F : C.Map D)

theorem midExact_of_kernel
    (epi : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt → f.Epi → (F.arr f).Epi)
    (kernel : ∀ g : C.Arr, F.Dom g.src → F.Dom g.tgt →
      ∃ i : C.Arr, F.Dom i.src ∧ i.Mono ∧ Exact i g ∧ Exact (F.arr i) (F.arr g)) :
    F.MidExact where
  mid {f g} h d e k := by
    obtain ⟨i, s, m, p, q⟩ := kernel g (h.mid ▸ e) k
    have t := p.mid.trans h.mid.symm
    have u : f.im = i.im := h.eq.trans p.eq.symm
    have z := epi (f.into i) (by exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f i)) d) (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_into f i)) s) (epi_into m t.symm u)
    (focus (rewrite [← comp_into m t.symm u.le, arr_comp]; rotate_left; exact tgt_into f i; exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f i)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_into f i)) s; exact Eq.mpr (congrArg (fun x => F.1 x) t) e))
    exact q.pre z (by exact Eq.trans (Eq.trans (tgt_arr F (into f i)) (congrArg (fun x => F.5 x) (tgt_into f i))) (Eq.symm (src_arr F i)))

theorem epi_arr_of_exactOn [C.Reg] [F.ClosedSub] [F.ExactOn] {f : C.Arr}
    (h : f.Epi) (d : F.Dom f.src) (e : F.Dom f.tgt) : (F.arr f).Epi := by
  have p : ShortExact (f.src.incl f.ker) f :=
    ⟨⟨by (focus (rename_i auxH2 _ _; exact tgt_incl (src f) (ker f))), im_incl (by exact ker_le_full f)⟩, by (focus (rename_i auxH2 _ _; exact mono_incl (src f) (ker f))), h⟩
  exact (F.shortExact_arr p (by (focus (rename_i auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (src f) (ker f))) (dom_sub F d (ker f))))) (by (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl (src f) (ker f))) d))) e).epi

theorem mono_arr_of_exactOn [C.Coker] [F.ClosedQuot] [F.ExactOn] {f : C.Arr}
    (h : f.Mono) (d : F.Dom f.src) (e : F.Dom f.tgt) : (F.arr f).Mono := by
  have p : ShortExact f (f.tgt.proj f.im) :=
    ⟨⟨by (focus (rename_i auxH2 _ _; exact Eq.symm (src_proj (tgt f) (im f)))), (ker_proj (by exact im_le_full f)).symm⟩, h, by (focus (rename_i auxH2 _ _; exact epi_proj (tgt f) (im f)))⟩
  exact (F.shortExact_arr p d e (by (focus (rename_i auxH2 auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_proj (tgt f) (im f))) (dom_quot F e (im f)))))).mono

theorem midExact_of_exactOn [C.Ab] [F.ClosedSub] [F.ClosedQuot] [F.ExactOn] :
    F.MidExact := by
  apply F.midExact_of_kernel (fun _ d e h => F.epi_arr_of_exactOn h d e)
  intro g d e
  let p := g.src.proj g.ker
  have r : g.ker = p.ker := (ker_proj (by exact ker_le_full g)).symm
  have q := F.shortExact_arr (g.src.shortExact g.ker) (by (focus (rename_i auxH3 auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_incl (src g) (ker g)) (congrArg (fun x => sub (src g) x) r))) (dom_sub F d (ker p))))) (by (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl (src g) (ker g))) d))) (by (focus (rename_i auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r))) (dom_quot F d (ker p)))))
  unfold p at r
  have m := F.mono_arr_of_exactOn (mono_outOf (by (focus (rename_i auxH3 _ _ _; exact epi_proj (src g) (ker g)))) (by (focus (rename_i auxH3 _ _ _; exact Eq.symm (src_proj (src g) (ker g))))) r) (by (focus (rename_i auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_outOf g (proj (src g) (ker g))) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r)))) (dom_quot F d (ker (proj (src g) (ker g))))))) (by (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_outOf g (proj (src g) (ker g)))) e)))
  have k := q.toExact.post m (by (focus (rename_i auxH3 _ _ _; exact Eq.trans (Eq.trans (tgt_arr F (proj (src g) (ker g))) (congrArg (fun x => F.5 x) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r)))) (Eq.symm (Eq.trans (src_arr F (outOf g (proj (src g) (ker g)))) (congrArg (fun x => F.5 x) (Eq.trans (src_outOf g (proj (src g) (ker g))) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r)))))))))
  (focus (rewrite [← arr_comp, outOf_comp (by (focus (rename_i auxH3 _ _ _; exact epi_proj (src g) (ker g)))) (by (focus (rename_i auxH3 _ _ _; exact Eq.symm (src_proj (src g) (ker g))))) r.ge] at k; rotate_left; (focus (rename_i auxH3 _ _ _; exact Eq.trans (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r)) (Eq.symm (Eq.trans (src_outOf g (proj (src g) (ker g))) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r)))))); (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_proj (src g) (ker g))) d)); (focus (rename_i auxH3 _ auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_proj (src g) (ker g)) (congrArg (fun x => quot (src g) x) r))) (dom_quot F d (ker (proj (src g) (ker g)))))); (focus (rename_i auxH3 _ _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_outOf g (proj (src g) (ker g)))) e))))
  exact ⟨_, by (focus (rename_i auxH3 auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_incl (src g) (ker g)) (congrArg (fun x => sub (src g) x) r))) (dom_sub F d (ker (proj (src g) (ker g)))))), by (focus (rename_i auxH3 _ _ _; exact mono_incl (src g) (ker g))), ⟨by (focus (rename_i auxH3 _ _ _; exact tgt_incl (src g) (ker g))), im_incl (by exact ker_le_full g)⟩, k⟩

private theorem comap_im_formula {f g : C.Arr} (t : f.tgt = g.tgt) :
    f.comap g.im = (f.src.fst g.src).map (f.copair g).ker := by
  apply Cut.ext
  intro x
  rw [mem_comap, mem_map]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨y, hy, e⟩ := mem_im.mp h
    refine ⟨f.src.zip g.src x (-y), mem_ker.mpr ⟨by simp, ?_⟩, by simp [id_apply hx]⟩
    simp [t, e]
  · rintro ⟨z, hz, rfl⟩
    have k := (mem_ker.mp hz).2
    rw [copair_apply t] at k
    refine ⟨fst_mem .., ?_⟩
    rw [eq_neg_of_add_eq_zero_left k]
    exact Cut.neg_mem _ (g.apply_mem_im _)

variable [C.Reg]

namespace Canonical

def act (X : C.Ob) (U : C.Cut) : D.Cut := (F.arr (X.incl U)).im

variable [F.MidExact] [F.ClosedSub]
variable {X : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem image (d : F.Dom f.src) (e : F.Dom X) (t : f.tgt = X) :
    act F X f.im = (F.arr f).im := by
  have h : f.im = (X.incl f.im).im := (im_incl (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full X) t) (le_refl (full X))))).symm
  have k := F.epi_arr (epi_into (by (focus (rename_i auxH2 _ _; exact mono_incl X (im f)))) (by (focus (rename_i auxH2 _ _; exact Eq.trans t (Eq.symm (tgt_incl X (im f)))))) h) (by (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f (Ob.incl X (im f)))) d))) (by (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_into f (Ob.incl X (im f))) (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h)))) (dom_sub F e (im (Ob.incl X (im f)))))))
  (focus (rewrite [act, ← k.im_comp, ← F.arr_comp, comp_into (by (focus (rename_i auxH2 _ _; exact mono_incl X (im f)))) (by (focus (rename_i auxH2 _ _; exact Eq.trans t (Eq.symm (tgt_incl X (im f)))))) h.le]; rotate_left; (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_into f (Ob.incl X (im f))) (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h))) (Eq.symm (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h))))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f (Ob.incl X (im f)))) d)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (tgt_into f (Ob.incl X (im f))) (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h)))) (dom_sub F e (im (Ob.incl X (im f)))))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X (im f))) e)); (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_arr F (into f (Ob.incl X (im f)))) (congrArg (fun x => F.5 x) (Eq.trans (tgt_into f (Ob.incl X (im f))) (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h))))) (Eq.symm (Eq.trans (src_arr F (Ob.incl X (im f))) (congrArg (fun x => F.5 x) (Eq.trans (src_incl X (im f)) (congrArg (fun x => sub X x) h))))))); with_reducible rfl))

theorem kernel (d : F.Dom f.src) (e : F.Dom f.tgt) (t : f.src = X) :
    act F X f.ker = (F.arr f).ker := by
  subst X
  have p : Exact (f.src.incl f.ker) f := ⟨by (focus (rename_i auxH2 _ _; exact tgt_incl (src f) (ker f))), im_incl (by exact ker_le_full f)⟩
  exact (F.exact_arr p (by (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (src f) (ker f))) (dom_sub F d (ker f))))) (by (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl (src f) (ker f))) d))) e).eq

theorem map (d : F.Dom f.src) (e : F.Dom X) (t : f.tgt = X) (U : C.Cut) :
    act F X (f.map U) = (F.arr f).map (act F f.src U) := by
  (focus (rewrite [← im_comp_incl (X := f.src), image, arr_comp, im_comp, act]; rotate_left; (focus (rename_i auxH2 _ _; exact tgt_incl (src f) U)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (src f) U)) (dom_sub F d U))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl (src f) U)) d)); exact Eq.mpr (congrArg (fun x => F.1 x) t) e; (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_comp f (Ob.incl (src f) U)) (src_incl (src f) U))) (dom_sub F d U))); exact e; (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_comp f (Ob.incl (src f) U)) t)); exact Eq.refl (src f); with_reducible rfl))

theorem comap_im (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (t : g.tgt = f.tgt) :
    act F f.src (f.comap g.im) = (F.arr f).comap (F.arr g).im := by
  (focus (rewrite [comap_im_formula, map, kernel, ← copair_addator, ker_comp, ← fst_addator,
    map_comp, Epi.map_comap, comap_im_formula, src_arr, src_arr]; rotate_left; exact Eq.trans (tgt_arr F f) (Eq.symm (Eq.trans (tgt_arr F g) (congrArg (fun x => F.5 x) t))); exact Iso.epi (iso_addator F d k); exact le_trans (ker_le_full (copair (arr F f) (arr F g))) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (tgt (addator F (src f) (src g)))) (Eq.trans (src_copair (arr F f) (arr F g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (arr F g))) (src_arr F f)) (congrArg (fun x => HasPlus.plus (ob F (src f)) x) (src_arr F g))))) (congrArg (fun x => full (HasPlus.plus (ob F (src f)) (ob F (src g))) ≤ full x) (tgt_addator F (src f) (src g)))) (le_refl (full (HasPlus.plus (ob F (src f)) (ob F (src g)))))); exact Eq.trans (tgt_addator F (src f) (src g)) (Eq.symm (Eq.trans (src_copair (arr F f) (arr F g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (arr F g))) (src_arr F f)) (congrArg (fun x => HasPlus.plus (ob F (src f)) x) (src_arr F g))))); exact Eq.symm t; exact d; exact k; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (src_copair f g)) (dom_plus F d k); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_copair f g)) e; exact Eq.trans (src_copair f g) (Eq.symm (src_fst (src f) (src g))); exact Eq.mpr (congrArg (fun x => F.1 x) (src_fst (src f) (src g))) (dom_plus F d k); exact d; exact tgt_fst (src f) (src g); exact Eq.symm t; with_reducible rfl))

theorem inf (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    act F X (U ⊓ V) = act F X U ⊓ act F X V := by
  (focus (rewrite [← im_incl u, ← im_incl v, ← map_comap, map, comap_im, map_comap, image, image]; rotate_left; (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V))); exact d; (focus (rename_i auxH2 _ _; exact tgt_incl X V)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); exact d; (focus (rename_i auxH2 _ _; exact tgt_incl X U)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V))); (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_incl X V) (Eq.symm (tgt_incl X U)))); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); exact d; (focus (rename_i auxH2 _ _; exact tgt_incl X U)); with_reducible rfl))

theorem sup (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    act F X (U ⊔ V) = act F X U ⊔ act F X V := by
  (focus (rewrite [← im_incl u, ← im_incl v, ← im_copair, image, ← copair_addator,
    Epi.im_comp, im_copair, image, image]; rotate_left; (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V))); exact d; (focus (rename_i auxH2 _ _; exact tgt_incl X V)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); exact d; (focus (rename_i auxH2 _ _; exact tgt_incl X U)); (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_arr F (Ob.incl X U)) (congrArg (fun x => F.5 x) (tgt_incl X U))) (Eq.symm (Eq.trans (tgt_arr F (Ob.incl X V)) (congrArg (fun x => F.5 x) (tgt_incl X V)))))); (focus (rename_i auxH2 _ auxH0; exact Iso.epi (iso_addator F (Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U)) (Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V))))); (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt_addator F (src (Ob.incl X U)) (src (Ob.incl X V))) (Eq.trans (congrArg (fun x => HasPlus.plus (F.5 x) (ob F (src (Ob.incl X V)))) (src_incl X U)) (congrArg (fun x => HasPlus.plus (F.5 (sub X U)) (F.5 x)) (src_incl X V)))) (Eq.symm (Eq.trans (src_copair (arr F (Ob.incl X U)) (arr F (Ob.incl X V))) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (arr F (Ob.incl X V)))) (Eq.trans (src_arr F (Ob.incl X U)) (congrArg (fun x => F.5 x) (src_incl X U)))) (congrArg (fun x => HasPlus.plus (F.5 (sub X U)) x) (Eq.trans (src_arr F (Ob.incl X V)) (congrArg (fun x => F.5 x) (src_incl X V))))))))); (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_incl X U) (Eq.symm (tgt_incl X V)))); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F d U))); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) (dom_sub F d V))); (focus (rename_i auxH2 _ _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d)); (focus (rename_i auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans (src_copair (Ob.incl X U) (Ob.incl X V)) (Eq.trans (congrArg (fun x => HasPlus.plus x (src (Ob.incl X V))) (src_incl X U)) (congrArg (fun x => HasPlus.plus (sub X U) x) (src_incl X V))))) (dom_plus F (dom_sub F d U) (dom_sub F d V)))); exact d; (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_copair (Ob.incl X U) (Ob.incl X V)) (tgt_incl X U))); (focus (rename_i auxH2 _ _; exact Eq.trans (tgt_incl X U) (Eq.symm (tgt_incl X V)))); with_reducible rfl))

def data : F.PPData where
  cut := act F
  bot {X} _ := by (focus (rewrite [← im_zero X X, image, arr_zero, im_zero]; rotate_left; (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_zero X X)) auxH0)); (focus (rename_i auxH0; exact auxH0)); exact tgt_zero X X; with_reducible rfl))
  full {X} _ := by (focus (rewrite [← im_id X, image, arr_id, im_id]; rotate_left; (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_id X)) auxH0)); (focus (rename_i auxH0; exact auxH0)); exact tgt_id X; with_reducible rfl))
  inf := inf F
  sup := sup F
  map d e _ := map F d e rfl _
  comap _ _ u := by (focus (rewrite [← im_incl u, comap_im, image]; rotate_left; (focus (rename_i auxH6 _ auxH4 auxH3 auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (tgt auxH3) auxH2)) (dom_sub F auxH0 auxH2))); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH6 _ _ auxH3 auxH2 _ _; exact tgt_incl (tgt auxH3) auxH2)); (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH6 _ auxH4 auxH3 auxH2 _ auxH0; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl (tgt auxH3) auxH2)) (dom_sub F auxH0 auxH2))); (focus (rename_i auxH6 _ _ auxH3 auxH2 _ _; exact tgt_incl (tgt auxH3) auxH2)); with_reducible rfl))

end Canonical


abbrev canonicalPP [F.MidExact] [F.ClosedSub] : F.PP :=
  (Canonical.data F).pp

theorem cut_eq_im [F.PP] {X : C.Ob} {U} (d : F.Dom X) (e : F.Dom (X.sub U))
    (u : U ≤ X.full) :
    F.cut U = (F.arr (X.incl U)).im := by (focus (rewrite [← cut_im, im_incl]; rotate_left; exact u; (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) e)); (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d)); with_reducible rfl))

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Maps.RegPP
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

abbrev regPP {C D : Sheet} [C.Reg]
    (F : C.Map D) [F.MidExact] [F.ClosedSub] : F.PP :=
  F.canonicalPP

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Maps.StrictBuilder
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr

variable {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D)

structure StrictData : Prop where
  dom_one : F.Dom 1
  dom_mul {X Y} : F.Dom X → F.Dom Y → F.Dom (X*Y)
  ob_one : F.ob 1 = 1
  arr_mul (f g : C.Arr) :
    F.Dom f.src → F.Dom f.tgt → F.Dom g.src → F.Dom g.tgt →
      F.arr (f*g) = F.arr f * F.arr g
  arr_swap (X Y) : F.Dom X → F.Dom Y →
    F.arr (X.swap Y) = (F.ob X).swap (F.ob Y)

theorem strictData [F.Total]
    (one : F.ob 1 = 1)
    (mul : ∀ f g, F.arr (f*g) = F.arr f * F.arr g)
    (swap : ∀ X Y, F.arr (X.swap Y) = (F.ob X).swap (F.ob Y)) : F.StrictData where
  dom_one := Total.all _
  dom_mul _ _ := Total.all _
  ob_one := one
  arr_mul f g _ _ _ _ := mul f g
  arr_swap X Y _ _ := swap X Y

namespace StrictData
variable {F} (h : F.StrictData)
include h

theorem ob_mul {X Y} (x : F.Dom X) (y : F.Dom Y) :
    F.ob (X*Y) = F.ob X * F.ob Y := by
  simpa only [src_arr, src_swap] using congrArg Arr.src (h.arr_swap X Y x y)

def split (F : C.Map D) (X Y : C.Ob) : D.Arr :=
  (Arr.comp ((F.ob X * F.ob Y).id)  ((F.ob (X*Y)).id))

theorem split_eq {X Y} (x : F.Dom X) (y : F.Dom Y) :
    split F X Y = (F.ob X * F.ob Y).id := by
  rw [split, h.ob_mul x y, comp_id (src_id _)]

theorem split_one_left (X) (x : F.Dom X) :
    (Arr.comp (1 * (F.ob X).id)  (split F 1 X)) = (F.ob X).id := by
  rw [h.split_eq h.dom_one x, h.ob_one, one_mul, one_mul, comp_id (src_id _)]

theorem split_one_right (X) (x : F.Dom X) :
    (Arr.comp ((F.ob X).id * 1)  (split F X 1)) = (F.ob X).id := by
  rw [h.split_eq x h.dom_one, h.ob_one, mul_one, mul_one, comp_id (src_id _)]

theorem assoc (X Y Z) (x : F.Dom X) (y : F.Dom Y) (z : F.Dom Z) :
    (Arr.comp (split F X Y * (F.ob Z).id)  (split F (X*Y) Z)) =
      (Arr.comp ((F.ob X).id * split F Y Z)  (split F X (Y*Z))) := by
  rw [h.split_eq x y, h.split_eq y z, h.split_eq (h.dom_mul x y) z,
    h.split_eq x (h.dom_mul y z), h.ob_mul x y, h.ob_mul y z,
    ← id_mul, ← id_mul, mul_assoc]

theorem natural (f g : C.Arr) (fx : F.Dom f.src) (fy : F.Dom f.tgt)
    (gx : F.Dom g.src) (gy : F.Dom g.tgt) :
    (Arr.comp (F.arr f * F.arr g)  (split F f.src g.src)) = (Arr.comp (split F f.tgt g.tgt)  (F.arr (f*g))) := by
  rw [h.split_eq fx gx, h.split_eq fy gy, h.arr_mul _ _ fx fy gx gy,
    comp_id (by rw [src_mul, src_arr, src_arr]), id_comp (by rw [tgt_mul, tgt_arr, tgt_arr])]

theorem swap (X Y) (x : F.Dom X) (y : F.Dom Y) :
    (Arr.comp ((F.ob X).swap (F.ob Y))  (split F X Y)) = (Arr.comp (split F Y X)  (F.arr (X.swap Y))) := by
  rw [h.split_eq x y, h.split_eq y x, h.arr_swap _ _ x y,
    comp_id (src_swap ..), id_comp (tgt_swap ..)]

theorem unit_prop : ((Arr.On ((1:D.Arr))  (F.ob 1)  (1))) ∧ (1:D.Arr).Iso := by
  rw [h.ob_one]
  exact ⟨one_on, iso_one⟩

theorem split_iso (X Y) (x : F.Dom X) (y : F.Dom Y) : (split F X Y).Iso := by
  rw [h.split_eq x y]
  exact iso_id _

abbrev sym (h : F.StrictData) : F.Sym where
  dom_one := h.dom_one
  dom_mul := h.dom_mul
  unit := 1
  split := split F
  unit_on := h.unit_prop.1
  split_on _ _ := ⟨rfl, rfl⟩
  unit_iso := h.unit_prop.2
  split_iso := h.split_iso
  split_one_mul := h.split_one_left
  split_mul_one := h.split_one_right
  split_assoc := h.assoc
  natural := h.natural
  swap := h.swap

theorem strictMul : let := h.sym; F.StrictMul :=
  let := h.sym
  ⟨rfl, fun _ _ => h.split_eq⟩

end StrictData
end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- C03.Envelope.Move
section
namespace Conjectures.Bsd.SeedC03.Envelope
open Sheet Sheet.Arr Sheet.Ob

namespace Move

variable {W V : Coh} [W.Strict] [V.Strict]
  (g : W.G.Map V.G) [g.Total] [g.PP] [g.Sym] [g.Strict]
  {R : W.C.Ob → V.C.Ob → Prop}

structure Route where
  rel : W.C.Ob → V.C.Ob → Prop
  book : Logbook W V g rel
  deg {A B X} : rel A B → W.Reg A X →
    V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X
  total {A} : W.Bundle A → ∃ B, rel A B

variable {g}

theorem enlarge (h : Logbook W V g R)
    (pres : ∀ ⦃A B X⦄, R A B → W.Reg A X →
      V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X) :
    ∃ r : Route g, ∀ ⦃A B⦄, R A B → r.rel A B := by
  let t (A B) := ∃ P Q i, R P Q ∧ W.Isom P A i ∧ V.Isom Q B (g.arr i)
  have incl {A B} (a : R A B) : t A B := by
    refine ⟨_,_,_,a,W.isom_id (h.left a),?_⟩
    rw [g.arr_idT, ← h.eta a]
    exact V.isom_id (h.right a)
  have book : Logbook W V g t := by
    refine ⟨?_, ?_, ?_, incl h.one, ?_, ?_, ?_⟩
    · rintro A B ⟨_,_,_,_,m,_⟩; exact m.right
    · rintro A B ⟨_,_,_,_,_,n⟩; exact n.right
    · rintro A B ⟨_,_,_,_,m,n⟩
      rw [← n.on.tgt, g.tgt_arr, m.on.tgt]
    · rintro A B A' B' ⟨_,_,_,p,m,n⟩ ⟨_,_,_,q,k,l⟩
      exact ⟨_,_,_,h.mul p q,m.mul k, by rw [g.arr_mulT]; exact n.mul l⟩
    · rintro A B A' B' ⟨_,_,_,p,m,n⟩ ⟨_,_,_,q,k,l⟩
      exact ⟨_,_,_,h.plus p q,m.plus k, by rw [g.arr_plusT]; exact n.plus l⟩
    · intro A a
      obtain ⟨P,Q,p,i⟩ := h.covers a
      exact ⟨P,Q,incl p,i⟩
  refine ⟨⟨t,book,?_,?_⟩, fun _ _ => incl⟩
  · rintro A B X ⟨P,Q,i,p,m,n⟩ x
    have u := m.reg_comap x
    have e := m.iso.epi.map_comap (m.on.tgt.symm ▸ x.le)
    obtain ⟨y,d⟩ := pres p u
    have f : (g.arr i).map (g.cut (i.comap X)) = g.cut X := by
      (focus (rewrite [← g.cut_mapT, e]; rotate_left; exact comap_le_full i X; with_reducible rfl))
    refine ⟨f ▸ n.reg_map y, ?_⟩
    rw [← f, n.deg_map y, d, ← m.deg_map u, e]
  · intro A a
    obtain ⟨P,Q,p,f,hf,i⟩ := h.covers a
    have m := (W.isom_eta a hf i).inv
    exact ⟨_, P, Q, _, p, m, V.transport_isom (h.right p)
      (by rw [g.src_arr, m.on.src, h.eta p]) (g.iso_arrT m.iso)⟩

namespace Route

variable (r : Route g)
  {A C : W.C.Ob} {B D : V.C.Ob}

omit [W.Strict] [V.Strict] [g.Sym] [g.Strict] in
theorem d (a : r.rel A B) : V.d B = W.d A := by
  have e := (r.deg a (r.book.left a).reg_full).2
  rwa [g.cut_fullT, ← r.book.eta a, V.deg_full, W.deg_full] at e

theorem integral (a : r.rel A B) (c : r.rel C D) {f} (h : W.Integral A C f) :
    V.Integral B D (g.arr f) := by
  have ⟨x,e⟩ := r.deg (r.book.plus a c) h.rational.graph
  rw [g.cut_graphT] at x e
  have hf := h.on
  have q : V.Rational B D (g.arr f) :=
    ⟨r.book.right a, r.book.right c, by rw [r.book.eta a, r.book.eta c]; exact Iff.mpr on_iff ⟨Eq.trans (Map.src_arr g f) (congrArg (fun x => g.5 x) (And.left (Iff.mp on_iff hf))), Eq.trans (Map.tgt_arr g f) (congrArg (fun x => g.5 x) (And.right (Iff.mp on_iff hf)))⟩, x⟩
  apply q.pole_zero_iff.mp
  rw [Coh.pole, e, r.d a]
  exact h.pole_zero

theorem uniq (a : r.rel A B) (b : r.rel A D) : B = D := by
  have i := r.integral a b (W.integral_id (r.book.left a))
  rw [g.arr_idT, ← r.book.eta a] at i
  exact (i.isom (iso_id _) (by rw [r.d a, r.d b])).eq

def obj (A : W.C.Ob) : V.C.Ob :=
  have : Nonempty V.C.Ob := ⟨0⟩
  Classical.epsilon (r.rel A)

omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem graph (a : W.Bundle A) : r.rel A (r.obj A) :=
  Classical.epsilon_spec (r.total a)

omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem bundle (a : W.Bundle A) : V.Bundle (r.obj A) :=
  r.book.right (r.graph a)

omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem eta (a : W.Bundle A) : V.η.ob (r.obj A) = g.ob (W.η.ob A) :=
  r.book.eta (r.graph a)

theorem eq (a : r.rel A B) : r.obj A = B :=
  r.uniq (r.graph (r.book.left a)) a

theorem mul (a : W.Bundle A) (c : W.Bundle C) :
    r.obj (A * C) = r.obj A * r.obj C :=
  r.eq (r.book.mul (r.graph a) (r.graph c))

def arr (f : W.C.Arr) : V.C.Arr :=
  V.lift (r.obj f.src) (r.obj f.tgt) (g.arr (W.η.arr f))

omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem src (f) : (r.arr f).src = r.obj f.src := V.src_lift ..
omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem tgt (f) : (r.arr f).tgt = r.obj f.tgt := V.tgt_lift ..

theorem shadow {f : W.C.Arr} (a : W.Bundle f.src) (c : W.Bundle f.tgt) :
    V.η.arr (r.arr f) = g.arr (W.η.arr f) :=
  (r.integral (r.graph a) (r.graph c) (W.integral_eta a c (by exact Iff.mpr on_iff ⟨Eq.refl (Arr.src f), Eq.refl (Arr.tgt f)⟩))).eta_lift

omit [W.Strict] [V.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem arr_eq {f : W.C.Arr} {i : V.C.Arr} (a : W.Bundle f.src) (c : W.Bundle f.tgt)
    (hi : (Arr.On (i)  (r.obj f.src)  (r.obj f.tgt)))
    (e : V.η.arr i = g.arr (W.η.arr f)) :
    r.arr f = i :=
  V.lift_eq (r.bundle a) (r.bundle c) hi e

def F : W.C.Map V.C where
  Dom := W.Bundle
  dom_zero := W.bundle_zero
  dom_plus := Coh.Bundle.plus
  dom_iso i a := a.of_iso (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨Eq.refl (Arr.src auxH0), Eq.refl (Arr.tgt auxH0)⟩))) i
  ob := r.obj
  arr := r.arr
  src_arr := r.src
  tgt_arr := r.tgt
  arr_id' A a := by
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (src_id A)) a) (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (tgt_id A)) a) (by (focus (rename_i auxH3 _ _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_id (obj r A)) (Eq.symm (congrArg (fun x => obj r x) (src_id A))), Eq.trans (tgt_id (obj r A)) (Eq.symm (congrArg (fun x => obj r x) (tgt_id A)))⟩)))
    rw [V.η.arr_idT, W.η.arr_idT, g.arr_idT, r.eta a]
  arr_add' f l p a c := by
    apply r.arr_eq (by exact a) (by exact c) (by (focus (rename_i auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_add (arr r f) (arr r l)) (Eq.trans (src r f) (congrArg (fun x => obj r x) (And.left (Iff.mp par_iff p))))) (Eq.symm (congrArg (fun x => obj r x) (Eq.trans (src_add f l) (And.left (Iff.mp par_iff p))))), Eq.trans (Eq.trans (tgt_add (arr r f) (arr r l)) (Eq.trans (tgt r f) (congrArg (fun x => obj r x) (And.right (Iff.mp par_iff p))))) (Eq.symm (congrArg (fun x => obj r x) (Eq.trans (tgt_add f l) (And.right (Iff.mp par_iff p)))))⟩)))
    have la : W.Bundle l.src := p.1 ▸ a
    have lc : W.Bundle l.tgt := p.2 ▸ c
    (focus (rewrite [V.η.arr_addT, r.shadow, r.shadow, W.η.arr_addT, g.arr_addT]; rotate_left; exact Iff.mpr par_iff ⟨Eq.trans (Eq.trans (Map.src_arr (Coh.η W) f) (congrArg (fun x => (Coh.η W).5 x) (And.left (Iff.mp par_iff p)))) (Eq.symm (Map.src_arr (Coh.η W) l)), Eq.trans (Eq.trans (Map.tgt_arr (Coh.η W) f) (congrArg (fun x => (Coh.η W).5 x) (And.right (Iff.mp par_iff p)))) (Eq.symm (Map.tgt_arr (Coh.η W) l))⟩; exact Iff.mpr par_iff ⟨And.left (Iff.mp par_iff p), And.right (Iff.mp par_iff p)⟩; exact la; exact lc; exact a; exact c; (focus (rename_i auxH2 _ _; exact Iff.mpr par_iff ⟨Eq.trans (Eq.trans (src r f) (congrArg (fun x => obj r x) (And.left (Iff.mp par_iff p)))) (Eq.symm (src r l)), Eq.trans (Eq.trans (tgt r f) (congrArg (fun x => obj r x) (And.right (Iff.mp par_iff p)))) (Eq.symm (tgt r l))⟩)); with_reducible rfl))
  arr_comp' f l p a b c := by
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (src_comp f l)) a) (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (tgt_comp f l)) c) (by (focus (rename_i auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (arr r f) (arr r l)) (src r l)) (Eq.symm (congrArg (fun x => obj r x) (src_comp f l))), Eq.trans (Eq.trans (tgt_comp (arr r f) (arr r l)) (tgt r f)) (Eq.symm (congrArg (fun x => obj r x) (tgt_comp f l)))⟩)))
    have fb : W.Bundle f.src := p ▸ b
    (focus (rewrite [V.η.arr_compT, r.shadow, r.shadow, W.η.arr_compT, g.arr_compT]; rotate_left; exact Eq.trans (Eq.trans (Map.tgt_arr (Coh.η W) l) (congrArg (fun x => (Coh.η W).5 x) p)) (Eq.symm (Map.src_arr (Coh.η W) f)); exact p; exact a; exact b; exact fb; exact c; (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt r l) (congrArg (fun x => obj r x) p)) (Eq.symm (src r f)))); with_reducible rfl))

theorem strictData : r.F.StrictData where
  dom_one := W.bundle_one
  dom_mul := Coh.Bundle.mul
  ob_one := r.eq r.book.one
  arr_mul f l a b c d := by
    change W.Bundle _ at a b c d
    change r.arr _ = r.arr f * r.arr l
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (src_mul f l)) (Coh.Bundle.mul a c)) (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (tgt_mul f l)) (Coh.Bundle.mul b d))
    · rw [src_mul, tgt_mul, r.mul a c, r.mul b d]; (focus (rename_i auxH4 _ auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src_mul (arr r f) (arr r l)) (Eq.trans (congrArg (fun x => x * Arr.src (arr r l)) (src r f)) (congrArg (fun x => obj r (Arr.src f) * x) (src r l))), Eq.trans (tgt_mul (arr r f) (arr r l)) (Eq.trans (congrArg (fun x => x * Arr.tgt (arr r l)) (tgt r f)) (congrArg (fun x => obj r (Arr.tgt f) * x) (tgt r l)))⟩))
    (focus (rewrite [V.η.arr_mulT, r.shadow, r.shadow, W.η.arr_mulT, g.arr_mulT]; rotate_left; exact c; exact d; exact a; exact b; with_reducible rfl))
  arr_swap X Y x y := by
    change W.Bundle _ at x y
    change r.arr _ = (r.obj _).swap (r.obj _)
    apply r.arr_eq (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (src_swap X Y)) (Coh.Bundle.mul x y)) (by exact Eq.mpr (congrArg (fun x => Coh.Bundle W x) (tgt_swap X Y)) (Coh.Bundle.mul y x))
    · rw [src_swap, tgt_swap, r.mul x y, r.mul y x]; (focus (rename_i auxH4 _ auxH2 _ _; exact Iff.mpr on_iff ⟨src_swap (obj r X) (obj r Y), tgt_swap (obj r X) (obj r Y)⟩))
    rw [V.η.arr_swapT, W.η.arr_swapT, g.arr_swapT, r.eta x, r.eta y]

local instance : r.F.Sym := r.strictData.sym
local instance : r.F.StrictMul := r.strictData.strictMul

theorem saturated {f : W.C.Arr} (a : W.Bundle f.src) (b : W.Bundle f.tgt)
    (s : W.Saturated f.tgt f.im) :
    V.Saturated (r.obj f.tgt) (r.arr f).im := by
  rw [W.saturated_im_iff (show (Arr.On (f)  (f.src)  (f.tgt)) by exact Iff.mpr on_iff ⟨Eq.refl (Arr.src f), Eq.refl (Arr.tgt f)⟩) b] at s
  rw [V.saturated_im_iff (show (Arr.On (r.arr f)  (r.obj f.src)  (_)) by (focus (rename_i auxH2 _ _; exact Iff.mpr on_iff ⟨src r f, tgt r f⟩))) (r.bundle b),
    r.shadow a b, ← g.cut_kerT, ← g.cut_imT,
    (r.deg (r.graph a) (a.reg_ker rfl)).2, (r.deg (r.graph b) (b.reg_im rfl)).2, r.d (r.graph a)]
  exact s

local instance : r.F.MidExact where
  mid {f l} h a b c := by
    change W.Bundle _ at a b c
    have m := h.mid
    have lb : W.Bundle l.src := m ▸ b
    have s : W.Saturated f.tgt f.im := by
      rw [m, h.eq]; exact c.saturated_ker (by exact Iff.mpr on_iff ⟨Eq.refl (Arr.src l), Eq.refl (Arr.tgt l)⟩)
    change Exact (r.arr f) (r.arr l)
    refine ⟨by (focus (rename_i auxH2 _ _; exact Eq.trans (Eq.trans (tgt r f) (congrArg (fun x => obj r x) m)) (Eq.symm (src r l)))), (r.saturated a b s).eq_of_eta ((r.bundle c).saturated_ker (by (focus (rename_i auxH2 _ _; exact Iff.mpr on_iff ⟨Eq.trans (src r l) (Eq.symm (congrArg (fun x => obj r x) m)), tgt r l⟩)))) ?_⟩
    rw [V.η.cut_imT, V.η.cut_kerT, r.shadow a b, r.shadow lb c]
    exact (g.exact_arrT (W.η.exact_arrT h)).eq

local instance : r.F.ClosedSub where
  sub_closed m b := Coh.Bundle.of_mono b (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨Eq.refl (Arr.src auxH0), Eq.refl (Arr.tgt auxH0)⟩))) m

local instance : r.F.PP := r.F.regPP

local instance : r.F.FlatImage where
  flat_sub a hi m := ((r.bundle a).of_mono hi m).flat

local instance : AdditiveDomain W.Bundle :=
  ⟨W.bundle_zero, Coh.Bundle.plus, fun i a => a.of_iso (by (focus (rename_i auxH0; exact Iff.mpr on_iff ⟨Eq.refl (Arr.src auxH0), Eq.refl (Arr.tgt auxH0)⟩))) i⟩

local instance : TensorDomain W.Bundle := ⟨W.bundle_one, Coh.Bundle.mul⟩

abbrev j (W : Coh) [W.Strict] := Map.inclusion W.Bundle

local instance : (j W).Spans where
  presents A := by
    obtain ⟨p, rfl, a, e⟩ := W.exists_cover A
    exact ⟨p.src, a, p.src, p.src.id, p, ⟨src_id _, tgt_id _⟩, by exact Iso.mono (iso_id (Arr.src p)), by exact Iff.mpr on_iff ⟨Eq.refl (Arr.src p), Eq.refl (Arr.tgt p)⟩, e⟩

local instance : (j W).FlatImage where
  flat_sub a hi m := (Coh.Bundle.of_mono a hi m).flat

structure Good (H : W.C.Map V.C) [H.Sym] : Prop where
  obj {A : W.C.Ob} : W.Bundle A → H.ob A = r.obj A
  arr {f : W.C.Arr} : W.Bundle f.src → W.Bundle f.tgt → H.arr f = r.arr f
  unit : H.unit = 1
  split {A B : W.C.Ob} : W.Bundle A → W.Bundle B → H.split A B = (H.ob A * H.ob B).id



theorem good :
    ∃ (H : W.C.Map V.C) (_ : H.Total) (_ : H.PP) (_ : H.Sym), r.Good H := by
  obtain ⟨H, _, _, h⟩ := Abel.extend_aux (j W) r.F
    (fun _ _ _ _ e => e) (fun _ d => d) (fun H _ _ => ⟨H.regPP⟩)
  obtain ⟨_, k⟩ := Abel.extend_sym h
  have o {A : W.C.Ob} (a : W.Bundle A) : H.ob A = r.F.ob A := h.ob A a
  refine ⟨H, inferInstance, inferInstance, inferInstance,
    ⟨o, fun {f} => h.arr f, ?_, ?_⟩⟩
  · have e := k.unit
    rw [(j W).unit_eq_one, ← id_one] at e
    rwa [H.arr_idT, comp_id (by (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ auxH0; exact Eq.trans (Eq.trans (Map.src_unit H) (Eq.trans (o (Coh.bundle_one W)) (Map.ob_one (F r)))) (Eq.symm (Eq.trans (o (Coh.bundle_one W)) (Map.ob_one (F r))))))), r.F.unit_eq_one] at e
  · intro A B a b
    have e := k.split A B a b
    change (Arr.comp (H.split A B)  (H.arr (A * B).id)) = _ at e
    rw [o a, o b]
    rwa [H.arr_idT, comp_id (by (focus (rename_i auxH8 auxH7 auxH6 auxH5 auxH4 auxH3 _ _ auxH0; exact Eq.trans (Eq.trans (Map.src_split H A B) (o (Coh.Bundle.mul a b))) (Eq.symm (o (Coh.Bundle.mul a b)))))), r.F.split_id a b] at e

namespace Good

variable {r} {H : W.C.Map V.C} [H.Total] [H.PP] [H.Sym] (h : r.Good H)
include h

omit [H.Total] [H.PP] [W.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem bundle (a : W.Bundle A) : V.Bundle (H.ob A) := by
  rw [h.obj a]; exact r.bundle a

omit [H.Total] [H.PP] [W.Strict] [g.Sym] [g.Strict] in
theorem d0 (a : W.Bundle A) : V.d (H.ob A) = W.d A := by
  rw [h.obj a]; exact r.d (r.graph a)

omit [W.Strict] [g.Sym] [g.Strict] in
theorem d (A) : V.d (H.ob A) = W.d A := by
  obtain ⟨p, rfl, b, e⟩ := W.exists_cover A
  let i := p.src.incl p.ker
  have s : ShortExact i p := ⟨⟨tgt_incl .., im_incl p.ker_le_full⟩, mono_incl .., e⟩
  have l := V.d_shortExact (H.shortExact_arrT s)
  have t : W.Bundle i.tgt := s.mid.symm ▸ b
  have x := t.of_mono (show (Arr.On (i)  (i.src)  (i.tgt)) by exact Iff.mpr on_iff ⟨Eq.refl (Arr.src i), Eq.refl (Arr.tgt i)⟩) s.mono
  rw [H.tgt_arr, H.src_arr, H.tgt_arr, h.d0 t, h.d0 x, W.d_shortExact s] at l
  exact add_left_cancel l.symm

omit [H.Total] [H.PP] [W.Strict] [g.Total] [g.Sym] [g.Strict] in
theorem eta (a : W.Bundle A) :
    (V.η.comp H).ob A = (g.comp W.η).ob A := by
  rw [Map.comp_ob, h.obj a]; exact r.eta a

omit [H.Total] [H.PP] in
theorem shadow {f : W.C.Arr} (a : W.Bundle f.src) (b : W.Bundle f.tgt) :
    (V.η.comp H).arr f = (g.comp W.η).arr f := by
  rw [Map.comp_arr, h.arr a b]; exact r.shadow a b

theorem genIso : (j W).GeneratorIso (V.η.comp H) (g.comp W.η)
    (fun X => ((V.η.comp H).ob X).id) where
  on X a := ⟨src_id _, (tgt_id _).trans (h.eta a)⟩
  iso _ _ := iso_id _
  natural f a b := by
    change (Arr.comp ((g.comp W.η).arr f)  (_)) = (Arr.comp (_)  ((V.η.comp H).arr f))
    (focus (rewrite [← h.shadow a b, comp_id, id_comp]; rotate_left; exact Eq.trans (Eq.trans (Map.tgt_arr (Map.comp (Coh.η V) H) f) (Map.comp_ob (Coh.η V) H (Arr.tgt f))) (Eq.symm (Map.comp_ob (Coh.η V) H (Arr.tgt f))); exact Eq.trans (Eq.trans (Map.src_arr (Map.comp (Coh.η V) H) f) (Map.comp_ob (Coh.η V) H (Arr.src f))) (Eq.symm (Map.comp_ob (Coh.η V) H (Arr.src f))); with_reducible rfl))
  cuts X x U u := by
    change U ≤ X.full at u
    change W.Bundle X at x
    have a : W.Bundle (X.incl U).src := (src_incl X U).symm ▸ x.sub U
    have b : W.Bundle (X.incl U).tgt := (tgt_incl X U).symm ▸ x
    rw [map_id, inf_eq_left.mpr ((V.η.comp H).cut_le_fullT u),
      ← im_incl u, Map.cut_imT, Map.cut_imT, h.shadow a b]

omit h in
omit [W.Strict] [H.Total] [H.PP] in
theorem unit_eta : (V.η.comp H).unit = V.η.arr H.unit := by
  (focus (rewrite [Map.comp_unit, V.η.unit_eq_one, ← id_one, id_comp]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.tgt_arr (Coh.η V) (Map.unit H)) (Eq.trans (congrArg (fun x => (Coh.η V).5 x) (Map.tgt_unit H)) (Map.ob_one (Coh.η V))))); with_reducible rfl))

omit h in
omit [W.Strict] [H.Total] [H.PP] in
theorem split_eta (A B : W.C.Ob) :
    (V.η.comp H).split A B = V.η.arr (H.split A B) := by
  (focus (rewrite [Map.comp_split, V.η.split_idT, id_comp]; rotate_left; (focus (rename_i auxH1 auxH0; exact Eq.trans (Map.tgt_arr (Coh.η V) (Map.split H A B)) (Eq.trans (congrArg (fun x => (Coh.η V).5 x) (Map.tgt_split H A B)) (Map.ob_mul (Coh.η V) (Map.dom_all (Coh.η V) (Map.ob H A)) (Map.dom_all (Coh.η V) (Map.ob H B)))))); with_reducible rfl))

omit [g.Total] [g.Sym] [g.Strict] [W.Strict] [H.Total] [H.PP] in
theorem unit_one : (V.η.comp H).unit = 1 := by
  rw [unit_eta, h.unit, V.η.arr_one]

omit [g.Total] [g.Sym] [g.Strict] [W.Strict] [H.Total] [H.PP] in
theorem split_id {A B : W.C.Ob} (a : W.Bundle A) (b : W.Bundle B) :
    (V.η.comp H).split A B = ((V.η.comp H).ob A * (V.η.comp H).ob B).id := by
  rw [split_eta, h.split a b, V.η.arr_idT, V.η.ob_mulT]
  rfl

theorem monoidal (n : (V.η.comp H).Trans (g.comp W.η))
    (e : ∀ A, W.Bundle A → n.app A = ((V.η.comp H).ob A).id) :
    n.Monoidal := by
  apply Abel.monoidal (j W) n
  · rw [e _ W.bundle_one, h.eta W.bundle_one, (g.comp W.η).unit_eq_one,
      (g.comp W.η).ob_one, h.unit_one, ← id_one, comp_id (by exact src_id 1)]
  · intro X Y x y
    rw [show (j W).ob X = X from rfl, show (j W).ob Y = Y from rfl]
    change W.Bundle X at x
    change W.Bundle Y at y
    rw [(g.comp W.η).split_idT, h.split_id x y, e _ (x.mul y), e _ x, e _ y,
      h.eta (x.mul y), h.eta x, h.eta y, (g.comp W.η).ob_mulT, ← id_mul]

theorem adjust (rk : ∀ X, (g.ob X).rk = X.rk) :
    ∃ i, Coh.CanAdjust H g i ∧ ∀ A, W.Bundle A → i A = (V.η.ob (H.ob A)).id := by
  obtain ⟨n, iso, e⟩ := Abel.extend_iso h.genIso
  have m := h.monoidal n e
  refine ⟨n.app, ⟨rk, h.bundle, h.d, n.on, fun A => iso _ (by (focus (rename_i auxH2 _ _; exact Iff.mpr (Map.comp_dom (Coh.η V) H A) ⟨Map.dom_all H A, Map.dom_all (Coh.η V) (Map.ob H A)⟩))),
    fun f => (n.natural' f (by (focus (rename_i auxH2 _ _; exact Iff.mpr (Map.comp_dom (Coh.η V) H (Arr.src f)) ⟨Map.dom_all H (Arr.src f), Map.dom_all (Coh.η V) (Map.ob H (Arr.src f))⟩))) (by (focus (rename_i auxH2 _ _; exact Iff.mpr (Map.comp_dom (Coh.η V) H (Arr.tgt f)) ⟨Map.dom_all H (Arr.tgt f), Map.dom_all (Coh.η V) (Map.ob H (Arr.tgt f))⟩)))).symm, ?_, ?_⟩, e⟩
  · rw [← unit_eta, ← m.unit]
    (focus (rewrite [(g.comp W.η).unit_eq_one, ← id_one,
      id_comp ((n.on _).tgt.trans (g.comp W.η).ob_one)]; with_reducible rfl))
  · intro A B
    (focus (rewrite [← split_eta, ← m.split, (g.comp W.η).split_idT,
      id_comp ((n.on _).tgt.trans ((g.comp W.η).ob_mulT _ _))]; rotate_left; (focus (rename_i auxH2 _ _; exact Iff.mpr (Map.comp_dom (Coh.η V) H A) ⟨Map.dom_all H A, Map.dom_all (Coh.η V) (Map.ob H A)⟩)); (focus (rename_i auxH2 _ _; exact Iff.mpr (Map.comp_dom (Coh.η V) H B) ⟨Map.dom_all H B, Map.dom_all (Coh.η V) (Map.ob H B)⟩)); with_reducible rfl))

end Good

theorem move (rk : ∀ X, (g.ob X).rk = X.rk) :
    ∃ K : W.Map V, K.Over g ∧ ∀ ⦃A B⦄, r.rel A B → K.c.ob A = B := by
  obtain ⟨H, _, _, _, h⟩ := r.good
  obtain ⟨i, k, id⟩ := h.adjust rk
  obtain ⟨K, τ, overH, iso, _, e⟩ := Coh.SF.strictifier.adjust k
  refine ⟨K, overH, ?_⟩
  intro A B p
  have a := r.book.left p
  rw [← r.eq p, ← h.obj a]
  exact (V.isom (h.bundle a) (τ.on A) (iso A (by (focus (rename_i auxH3 _ _ _; exact Map.dom_all H A))))
    ((e A).trans (id A a))).eq.symm

end Route
end Move

theorem transports : Transports where
  extend h rk pres := by
    obtain ⟨r, incl⟩ := Move.enlarge h pres
    obtain ⟨K, overH, eq⟩ := r.move rk
    exact ⟨K, overH, fun _ _ p => eq (incl p)⟩

end Conjectures.Bsd.SeedC03.Envelope
end
