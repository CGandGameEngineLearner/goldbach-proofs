import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step5

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
-- Cat.Maps.Reflection
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr
variable {C D E : Sheet} (F : C.Map D)
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

section
variable [F.PP] [F.Reflects]

theorem cut_le_cut (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut U ≤ F.cut V ↔ U ≤ V :=
  ⟨Reflects.le_of d u v, fun h => F.cut_mono h⟩

theorem cut_inj (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    F.cut U = F.cut V ↔ U = V :=
  ⟨fun h => le_antisymm ((F.cut_le_cut d u v).mp h.le)
    ((F.cut_le_cut d v u).mp h.ge), congrArg F.cut⟩

theorem mono_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Mono ↔ f.Mono := by
  unfold Mono
  (focus (rewrite [← cut_ker, ← F.cut_inj d f.ker_le_full bot_le, cut_bot]; rotate_left; exact d; exact e; with_reducible rfl))

theorem epi_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Epi ↔ f.Epi := by
  unfold Epi
  (focus (rewrite [← cut_im, tgt_arr, ← F.cut_inj e f.im_le_full le_rfl, cut_full]; rotate_left; exact e; exact d; exact e; with_reducible rfl))

theorem iso_arr_iff (d : F.Dom f.src) (e : F.Dom f.tgt) :
    (F.arr f).Iso ↔ f.Iso :=
  and_congr (F.mono_arr_iff d e) (F.epi_arr_iff d e)

theorem exact_arr_iff (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    Exact (F.arr f) (F.arr g) ↔ Exact f g := by
  refine ⟨fun h => ⟨m, ?_⟩, fun h => F.exact_arr h d e k⟩
  have : F.Dom g.src := m ▸ e
  (focus (rewrite [← F.cut_inj e, cut_im, cut_ker, h.eq]; rotate_left; exact this; exact k; exact d; exact e; exact im_le_full f; exact le_trans (ker_le_full g) (Eq.mpr (congrArg (fun x => full (src g) ≤ full x) m) (le_refl (full (src g)))); with_reducible rfl))

theorem shortExact_arr_iff (m : f.tgt = g.src)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.tgt) :
    ShortExact (F.arr f) (F.arr g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(F.exact_arr_iff m d e k).mp h.toExact, (F.mono_arr_iff d e).mp h.mono,
    (F.epi_arr_iff (m ▸ e) k).mp h.epi⟩,
  fun h => F.shortExact_arr h d e k⟩

namespace Link
variable {F}

theorem cut_le_cut (l : F.Link) (u : U ≤ l.src.full) :
    l.cut U ≤ l.cut V ↔ U ≤ V := by
  (focus (rewrite [l.cut_eq u, cut, Mono.map_le_map_iff, F.cut_le_cut l.dom]; rotate_left; exact u; exact inf_le_right; exact Iso.mono (isIso l); (focus (rename_i auxH1 _; exact Eq.mpr (congrArg (fun x => Map.cut F U ≤ full x) (src_iso l)) (Map.cut_le_full F (dom l) u)))))
  exact ⟨fun h => le_trans h inf_le_left, fun h => le_inf h u⟩

theorem cut_inj (l : F.Link) (u : U ≤ l.src.full) (v : V ≤ l.src.full) :
    l.cut U = l.cut V ↔ U = V :=
  ⟨fun h => le_antisymm ((l.cut_le_cut u).mp h.le) ((l.cut_le_cut v).mp h.ge),
    congrArg l.cut⟩

theorem mono_arr_iff (l m : F.Link) (h : (Arr.On (f)  (l.src)  (m.src))) :
    (l.arr m f).Mono ↔ f.Mono := by
  unfold Mono
  (focus (rewrite [← cut_ker, ← l.cut_bot, cut_inj]; rotate_left; exact le_trans (ker_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full (src l)) (And.left (Iff.mp on_iff h))) (le_refl (full (src l)))); exact Cut.wt_bot_le (full (src l)); exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff h), And.right (Iff.mp on_iff h)⟩; with_reducible rfl))

theorem epi_arr_iff (l m : F.Link) (h : (Arr.On (f)  (l.src)  (m.src))) :
    (l.arr m f).Epi ↔ f.Epi := by
  unfold Epi
  (focus (rewrite [← cut_im, tgt_arr, ← m.cut_full_of h.tgt, cut_inj]; rotate_left; exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full (src m)) (And.right (Iff.mp on_iff h))) (le_refl (full (src m)))); exact Eq.mpr (congrArg (fun x => full x ≤ full (src m)) (And.right (Iff.mp on_iff h))) (le_refl (full (src m))); exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff h), And.right (Iff.mp on_iff h)⟩; with_reducible rfl))

theorem iso_arr_iff (l m : F.Link) (h : (Arr.On (f)  (l.src)  (m.src))) :
    (l.arr m f).Iso ↔ f.Iso :=
  and_congr (mono_arr_iff l m h) (epi_arr_iff l m h)

theorem exact_arr_iff (l m n : F.Link) (hf : (Arr.On (f)  (l.src)  (m.src))) (hg : (Arr.On (g)  (m.src)  (n.src))) :
    Exact (l.arr m f) (m.arr n g) ↔ Exact f g := by
  refine ⟨fun h => ⟨by exact Eq.trans (And.right (Iff.mp on_iff hf)) (Eq.symm (And.left (Iff.mp on_iff hg))), ?_⟩, exact_arr l m n hf hg⟩
  (focus (rewrite [← m.cut_inj, cut_im l, cut_ker _ n, h.eq]; rotate_left; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hg), And.right (Iff.mp on_iff hg)⟩; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff hf), And.right (Iff.mp on_iff hf)⟩; exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => full x ≤ full (src m)) (And.right (Iff.mp on_iff hf))) (le_refl (full (src m)))); exact le_trans (ker_le_full g) (Eq.mpr (congrArg (fun x => full x ≤ full (src m)) (And.left (Iff.mp on_iff hg))) (le_refl (full (src m)))); with_reducible rfl))

theorem shortExact_arr_iff (l m n : F.Link)
    (hf : (Arr.On (f)  (l.src)  (m.src))) (hg : (Arr.On (g)  (m.src)  (n.src))) :
    ShortExact (l.arr m f) (m.arr n g) ↔ ShortExact f g :=
  ⟨fun h => ⟨(exact_arr_iff l m n hf hg).mp h.toExact, (mono_arr_iff l m hf).mp h.mono,
    (epi_arr_iff m n hg).mp h.epi⟩,
    shortExact_arr l m n hf hg⟩

theorem isGraph_cut_iff (l m : F.Link) (u : U ≤ ((HasPlus.plus (l.src)  (m.src))).full) :
    l.tgt.IsGraph m.tgt (((HasPlus.plus (l)  (m))).cut U) ↔ l.src.IsGraph m.src U := by
  constructor
  · intro h
    refine ⟨u, ?_, ?_⟩
    · (focus (rewrite [← l.cut_inj, cut_map ((HasPlus.plus (l)  (m))), arr_fst, h.total, cut_full]; rotate_left; exact Iff.mpr on_iff ⟨Eq.trans (src_fst (src l) (src m)) (Eq.symm (src_plus l m)), tgt_fst (src l) (src m)⟩; exact le_trans (map_le_full (Ob.fst (src l) (src m)) U) (Eq.mpr (congrArg (fun x => full x ≤ full (src l)) (tgt_fst (src l) (src m))) (le_refl (full (src l)))); exact le_refl (full (src l)); with_reducible rfl))
    · (focus (rewrite [← m.cut_inj, cut_comap _ ((HasPlus.plus (l)  (m))), arr_inr, h.single, cut_bot]; rotate_left; exact Iff.mpr on_iff ⟨src_inr (src l) (src m), Eq.trans (tgt_inr (src l) (src m)) (Eq.symm (src_plus l m))⟩; exact le_trans (comap_le_full (Ob.inr (src l) (src m)) U) (Eq.mpr (congrArg (fun x => full x ≤ full (src m)) (src_inr (src l) (src m))) (le_refl (full (src m)))); exact Cut.wt_bot_le (full (src m)); with_reducible rfl))
  · intro h
    obtain ⟨f, t, rfl⟩ := h.exists_arr
    (focus (rewrite [cut_graph]; rotate_left; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff t), And.right (Iff.mp on_iff t)⟩))
    exact (arr_on ..).isGraph

end Link

instance (priority := 100) : F.Faithful where
  inj {f g} p d e h := by
    have gs : g.src = f.src := p.src.symm
    have gt : g.tgt = f.tgt := p.tgt.symm
    clear p
    (focus (rewrite [← graph_inj, ← ((HasPlus.plus (F.link f.src)  (F.link f.tgt))).cut_inj, Link.cut_graph,
      Link.cut_graph, link_arr, link_arr, h]; rotate_left; exact Iff.mpr on_iff ⟨gs, gt⟩; exact d; exact e; exact Iff.mpr on_iff ⟨Eq.refl (src f), Eq.refl (tgt f)⟩; exact d; exact e; exact Iff.mpr on_iff ⟨Eq.trans gs (Eq.symm (src_link F d)), Eq.trans gt (Eq.symm (src_link F e))⟩; exact Iff.mpr on_iff ⟨Eq.symm (src_link F d), Eq.symm (src_link F e)⟩; exact le_trans (graph_le_full f) (Eq.mpr (congrArg (fun x => full (HasPlus.plus (src f) (tgt f)) ≤ full x) (Eq.trans (Link.src_plus (link F (src f)) (link F (tgt f))) (Eq.trans (congrArg (fun x => HasPlus.plus x (Link.src (link F (tgt f)))) (src_link F d)) (congrArg (fun x => HasPlus.plus (src f) x) (src_link F e))))) (le_refl (full (HasPlus.plus (src f) (tgt f))))); exact le_trans (graph_le_full g) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (Link.src (HasPlus.plus (link F (src f)) (link F (tgt f))))) (Eq.trans (congrArg (fun x => HasPlus.plus x (tgt g)) gs) (congrArg (fun x => HasPlus.plus (src f) x) gt))) (congrArg (fun x => full (HasPlus.plus (src f) (tgt f)) ≤ full x) (Eq.trans (Link.src_plus (link F (src f)) (link F (tgt f))) (Eq.trans (congrArg (fun x => HasPlus.plus x (Link.src (link F (tgt f)))) (src_link F d)) (congrArg (fun x => HasPlus.plus (src f) x) (src_link F e)))))) (le_refl (full (HasPlus.plus (src f) (tgt f))))); exact Iff.mpr par_iff ⟨Eq.symm gs, Eq.symm gt⟩; with_reducible rfl))

end

theorem arr_inj [F.Faithful] (p : f.Par g) (d : F.Dom f.src) (e : F.Dom f.tgt) :
    F.arr f = F.arr g ↔ f = g :=
  ⟨Faithful.inj p d e, congrArg F.arr⟩

theorem Link.arr_inj {F : C.Map D} [F.Faithful] (l m : F.Link)
    (hf : (Arr.On (f)  (l.src)  (m.src))) (hg : (Arr.On (g)  (l.src)  (m.src))) :
    l.arr m f = l.arr m g ↔ f = g := by
  refine ⟨fun h => ?_, congrArg _⟩
  apply (F.arr_inj (by exact Iff.mpr par_iff ⟨Eq.trans (And.left (Iff.mp on_iff hf)) (Eq.symm (And.left (Iff.mp on_iff hg))), Eq.trans (And.right (Iff.mp on_iff hf)) (Eq.symm (And.right (Iff.mp on_iff hg)))⟩) (by exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp on_iff hf))) (dom l)) (by exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp on_iff hf))) (dom m))).mp
  apply m.isIso.mono.cancel (by exact Eq.trans (Eq.trans (Map.tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff hf)))) (Eq.symm (src_iso m))) (by exact Eq.trans (Eq.trans (Map.tgt_arr F g) (congrArg (fun x => F.5 x) (And.right (Iff.mp on_iff hg)))) (Eq.symm (src_iso m)))
  (focus (rewrite [← arr_iso l, ← arr_iso l, h]; rotate_left; exact And.left (Iff.mp on_iff hg); exact And.left (Iff.mp on_iff hf); with_reducible rfl))

section
variable [F.PP] [F.CutSurj]

theorem cut_surj (d : F.Dom X) {W : D.Cut} (w : W ≤ (F.ob X).full) :
    ∃ U, U ≤ X.full ∧ F.cut U = W := CutSurj.cut_surj X d W w

namespace Link
variable {F}

theorem cut_surj (l : F.Link) {W : D.Cut} (w : W ≤ l.tgt.full) :
    ∃ U, U ≤ l.src.full ∧ l.cut U = W := by
  obtain ⟨U, u, h⟩ := F.cut_surj l.dom (W := l.iso.comap W) (by exact le_trans (comap_le_full (iso l) W) (Eq.mpr (congrArg (fun x => full x ≤ full (ob F (src l))) (src_iso l)) (le_refl (full (ob F (src l))))))
  exact ⟨U, u, by (focus (rewrite [cut_eq, h, Epi.map_comap]; rotate_left; exact Iso.epi (isIso l); exact le_trans w (Eq.mpr (congrArg (fun x => full (tgt l) ≤ full x) (tgt_iso l)) (le_refl (full (tgt l)))); exact u; with_reducible rfl))⟩

private theorem arr_surj_aux [F.Reflects] (l m : F.Link) {g : D.Arr}
    (t : (Arr.On (g)  (l.tgt)  (m.tgt))) :
    ∃ f, ((Arr.On (f)  (l.src)  (m.src))) ∧ l.arr m f = g := by
  obtain ⟨U, u, h⟩ := ((HasPlus.plus (l)  (m))).cut_surj (W := g.graph) (by exact le_trans (graph_le_full g) (Eq.mpr (Eq.trans (congrArg (fun x => full x ≤ full (tgt (HasPlus.plus l m))) (Eq.trans (congrArg (fun x => HasPlus.plus x (Arr.tgt g)) (And.left (Iff.mp on_iff t))) (congrArg (fun x => HasPlus.plus (tgt l) x) (And.right (Iff.mp on_iff t))))) (congrArg (fun x => full (HasPlus.plus (tgt l) (tgt m)) ≤ full x) (tgt_plus l m))) (le_refl (full (HasPlus.plus (tgt l) (tgt m))))))
  have k := t.isGraph
  (focus (rewrite [← h, isGraph_cut_iff] at k; rotate_left; exact u))
  obtain ⟨f, s, rfl⟩ := k.exists_arr
  exact ⟨f, s, by (focus (rewrite [← graph_inj, ← cut_graph, h]; rotate_left; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff s), And.right (Iff.mp on_iff s)⟩; exact Iff.mpr par_iff ⟨Eq.trans (src_arr l m f) (Eq.symm (And.left (Iff.mp on_iff t))), Eq.trans (tgt_arr l m f) (Eq.symm (And.right (Iff.mp on_iff t)))⟩; with_reducible rfl))⟩

end Link

instance (priority := 100) [F.Reflects] : F.Full where
  surj X Y d e g t := by
    obtain ⟨f, s, h⟩ := (F.link X).arr_surj_aux (F.link Y) (g := g) (by exact Iff.mpr on_iff ⟨Eq.trans (And.left (Iff.mp on_iff t)) (Eq.symm (tgt_link F d)), Eq.trans (And.right (Iff.mp on_iff t)) (Eq.symm (tgt_link F e))⟩)
    (focus (rewrite [src_link, src_link] at s; rotate_left; exact e; exact d))
    (focus (rewrite [link_arr] at h; rotate_left; exact Iff.mpr on_iff ⟨And.left (Iff.mp on_iff s), And.right (Iff.mp on_iff s)⟩; exact d; exact e))
    exact ⟨f, s, h⟩

end

theorem arr_surj [F.Full] (d : F.Dom X) (e : F.Dom Y)
    {g : D.Arr} (t : (Arr.On (g)  (F.ob X)  (F.ob Y))) :
    ∃ f, ((Arr.On (f)  (X)  (Y))) ∧ F.arr f = g := Full.surj X Y d e g t

namespace Link
variable {F}

theorem arr_surj [F.Full] (l m : F.Link) {g : D.Arr} (t : (Arr.On (g)  (l.tgt)  (m.tgt))) :
    ∃ f, ((Arr.On (f)  (l.src)  (m.src))) ∧ l.arr m f = g := by
  obtain ⟨f, s, h⟩ := F.arr_surj l.dom m.dom (g := (Arr.comp (m.iso.inv)  ((Arr.comp (g)  (l.iso))))) (by exact Iff.mpr on_iff ⟨Eq.trans (src_comp (inv (iso m)) (Arr.comp g (iso l))) (Eq.trans (src_comp g (iso l)) (src_iso l)), Eq.trans (tgt_comp (inv (iso m)) (Arr.comp g (iso l))) (Eq.trans (tgt_inv (iso m)) (src_iso m))⟩)
  refine ⟨f, s, arr_eq _ _ s.src t.src ?_⟩
  (focus (rewrite [h, ← comp_assoc, Iso.comp_inv, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_comp g (iso l)) (And.right (Iff.mp on_iff t))) (Eq.symm (tgt_iso m)); exact isIso m; with_reducible rfl))

end Link

section
variable (X Y : C.Ob) (a : C.Arr → D.Arr) (g : D.Arr)

open Classical in
private def pickArr : C.Arr :=
  if h : ∃ f, ((Arr.On (f)  (X)  (Y))) ∧ a f = g then h.choose else X.zero Y

private theorem pickArr_on : (Arr.On (pickArr X Y a g)  (X)  (Y)) := by
  unfold pickArr
  split
  · rename_i h; exact h.choose_spec.1
  · exact Iff.mpr on_iff ⟨src_zero X Y, tgt_zero X Y⟩

private theorem pickArr_spec (h : ∃ f, ((Arr.On (f)  (X)  (Y))) ∧ a f = g) :
    a (pickArr X Y a g) = g := by rw [pickArr, dite_eq_left h]; exact h.choose_spec.2

variable (c : C.Cut → D.Cut) (W : D.Cut)

open Classical in
private def pickCut : C.Cut :=
  if h : ∃ U, U ≤ X.full ∧ c U = W then h.choose else ⊥

private theorem pickCut_le : pickCut X c W ≤ X.full := by
  unfold pickCut
  split
  · rename_i h; exact h.choose_spec.1
  · exact bot_le

private theorem pickCut_spec (h : ∃ U, U ≤ X.full ∧ c U = W) :
    c (pickCut X c W) = W := by rw [pickCut, dite_eq_left h]; exact h.choose_spec.2
end

def liftArr (X Y : C.Ob) : D.Arr → C.Arr := pickArr X Y F.arr
@[simp] theorem src_liftArr (X Y g) : (F.liftArr X Y g).src = X := (pickArr_on ..).src
@[simp] theorem tgt_liftArr (X Y g) : (F.liftArr X Y g).tgt = Y := (pickArr_on ..).tgt

theorem arr_liftArr_of_exists {g} (h : ∃ f, ((Arr.On (f)  (X)  (Y))) ∧ F.arr f = g) :
    F.arr (F.liftArr X Y g) = g := pickArr_spec _ _ _ _ h

theorem arr_liftArr [F.Full] (d : F.Dom X) (e : F.Dom Y) {g}
    (t : (Arr.On (g)  (F.ob X)  (F.ob Y))) : F.arr (F.liftArr X Y g) = g :=
  F.arr_liftArr_of_exists (F.arr_surj d e t)

theorem liftArr_arr [F.Faithful] (d : F.Dom X) (e : F.Dom Y) (s : (Arr.On (f)  (X)  (Y))) :
    F.liftArr X Y (F.arr f) = f :=
  (F.arr_inj (by exact Iff.mpr par_iff ⟨Eq.trans (src_liftArr F X Y (arr F f)) (Eq.symm (And.left (Iff.mp on_iff s))), Eq.trans (tgt_liftArr F X Y (arr F f)) (Eq.symm (And.right (Iff.mp on_iff s)))⟩) (by exact Eq.mpr (congrArg (fun x => F.1 x) (src_liftArr F X Y (arr F f))) d) (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_liftArr F X Y (arr F f))) e)).mp (F.arr_liftArr_of_exists ⟨f, s, rfl⟩)

section
variable [F.PP]

def liftCut (X : C.Ob) : D.Cut → C.Cut := pickCut X F.cut
theorem liftCut_le_full (X W) : F.liftCut X W ≤ X.full := pickCut_le ..

theorem cut_liftCut_of_exists {W} (h : ∃ U, U ≤ X.full ∧ F.cut U = W) :
    F.cut (F.liftCut X W) = W := pickCut_spec _ _ _ h

theorem cut_liftCut [F.CutSurj] (d : F.Dom X) {W} (w : W ≤ (F.ob X).full) :
    F.cut (F.liftCut X W) = W := F.cut_liftCut_of_exists (F.cut_surj d w)

theorem liftCut_cut [F.Reflects] (d : F.Dom X) (u : U ≤ X.full) :
    F.liftCut X (F.cut U) = U :=
  (F.cut_inj d (by (focus (rename_i auxH1 _; exact liftCut_le_full F X (cut F U)))) u).mp (F.cut_liftCut_of_exists ⟨U, u, rfl⟩)
end

namespace Link
variable {F}

def liftArr (l m : F.Link) : D.Arr → C.Arr :=
  pickArr l.src m.src (l.arr m)
@[simp] theorem src_liftArr (l m : F.Link) (g) :
    (l.liftArr m g).src = l.src := (pickArr_on ..).src
@[simp] theorem tgt_liftArr (l m : F.Link) (g) :
    (l.liftArr m g).tgt = m.src := (pickArr_on ..).tgt

theorem arr_liftArr_of_exists (l m : F.Link) {g}
    (h : ∃ f, ((Arr.On (f)  (l.src)  (m.src))) ∧ l.arr m f = g) :
    l.arr m (l.liftArr m g) = g := pickArr_spec _ _ _ _ h

theorem arr_liftArr [F.Full] (l m : F.Link) {g} (t : (Arr.On (g)  (l.tgt)  (m.tgt))) :
    l.arr m (l.liftArr m g) = g := l.arr_liftArr_of_exists m (l.arr_surj m t)

theorem liftArr_arr [F.Faithful] (l m : F.Link) (s : (Arr.On (f)  (l.src)  (m.src))) :
    l.liftArr m (l.arr m f) = f :=
  (l.arr_inj m (by exact Iff.mpr on_iff ⟨src_liftArr l m (arr l m f), tgt_liftArr l m (arr l m f)⟩) s).mp (l.arr_liftArr_of_exists m ⟨f, s, rfl⟩)

variable [F.PP]

def liftCut (l : F.Link) : D.Cut → C.Cut := pickCut l.src l.cut
theorem liftCut_le_full (l : F.Link) (W) : l.liftCut W ≤ l.src.full := pickCut_le ..

theorem cut_liftCut_of_exists (l : F.Link) {W} (h : ∃ U, U ≤ l.src.full ∧ l.cut U = W) :
    l.cut (l.liftCut W) = W := pickCut_spec _ _ _ h

theorem cut_liftCut [F.CutSurj] (l : F.Link) {W} (w : W ≤ l.tgt.full) :
    l.cut (l.liftCut W) = W := l.cut_liftCut_of_exists (l.cut_surj w)

theorem liftCut_cut [F.Reflects] (l : F.Link) (u : U ≤ l.src.full) :
    l.liftCut (l.cut U) = U :=
  (l.cut_inj (by (focus (rename_i auxH1 _; exact liftCut_le_full l (cut l U)))) u).mp (l.cut_liftCut_of_exists ⟨U, u, rfl⟩)
end Link

def liftLink (Z : D.Ob) : F.Link := Classical.epsilon fun l => l.tgt = Z

theorem tgt_liftLink_of_exists {Z : D.Ob} (h : ∃ l : F.Link, l.tgt = Z) :
    (F.liftLink Z).tgt = Z := Classical.epsilon_spec h

@[simp] theorem tgt_liftLink [F.EssSurj] (Z : D.Ob) : (F.liftLink Z).tgt = Z :=
  F.tgt_liftLink_of_exists (EssSurj.ess_surj Z)

instance (P : C.Ob → Prop) [AdditiveDomain P] : (inclusion P).Embeds where
  le_of _ _ _ _ _ h := h
  cut_surj _ _ V v := ⟨V, v, rfl⟩

instance : C.idMap.IsEquiv where
  ess_surj X := ⟨C.idMap.link X, by exact Eq.trans (tgt_link (idMap C) (Iff.mpr (inclusion_dom (fun x => True) X) True.intro)) (inclusion_ob (fun x => True) X)⟩

variable (G : D.Map E)

instance [F.Faithful] [G.Faithful] : (G.comp F).Faithful where
  inj p d e h :=
    (F.arr_inj p d.1 e.1).mp
      ((G.arr_inj (F.arr_par p) (by rw [src_arr]; exact d.2)
        (by rw [tgt_arr]; exact e.2)).mp h)

instance [F.Full] [G.Full] : (G.comp F).Full where
  surj X Y d e g t := by
    obtain ⟨a, ta, rfl⟩ := G.arr_surj d.2 e.2 t
    obtain ⟨f, tf, rfl⟩ := F.arr_surj d.1 e.1 ta
    exact ⟨f, tf, rfl⟩

instance [F.EssSurj] [G.EssSurj] : (G.comp F).EssSurj where
  ess_surj Z := by
    obtain ⟨m, rfl⟩ := EssSurj.ess_surj (F := G) Z
    obtain ⟨l, h⟩ := EssSurj.ess_surj (F := F) m.src
    have d : G.Dom (F.ob l.src) := by
      simpa using (G.dom_iso_iff l.isIso).mpr (by exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (Link.tgt_iso l) h)) (Link.dom m))
    exact ⟨⟨l.src, m.tgt, by exact Iff.mpr (comp_dom G F (Link.src l)) ⟨Link.dom l, d⟩, (Arr.comp (m.iso)  (G.arr l.iso)), by exact Iff.mpr on_iff ⟨Eq.trans (Eq.trans (src_comp (Link.iso m) (arr G (Link.iso l))) (Eq.trans (src_arr G (Link.iso l)) (congrArg (fun x => G.5 x) (Link.src_iso l)))) (Eq.symm (comp_ob G F (Link.src l))), Eq.trans (tgt_comp (Link.iso m) (arr G (Link.iso l))) (Link.tgt_iso m)⟩, by exact Iso.comp (Link.isIso m) (iso_arr G (Link.isIso l) (Eq.mpr (congrArg (fun x => G.1 x) (Link.src_iso l)) d)) (Eq.trans (Eq.trans (tgt_arr G (Link.iso l)) (congrArg (fun x => G.5 x) (Eq.trans (Link.tgt_iso l) h))) (Eq.symm (Link.src_iso m)))⟩, rfl⟩

variable [F.PP] [G.PP]

instance [F.Reflects] [G.Reflects] : (G.comp F).Reflects where
  le_of d _ _ _ _ h := by
    (focus (rewrite [comp_cut, comp_cut, G.cut_le_cut d.2, F.cut_le_cut d.1] at h; rotate_left; (focus (rename_i auxH1 _; exact auxH1)); (focus (rename_i auxH0; exact auxH0)); (focus (rename_i auxH8 _ _ _ auxH4 auxH3 _ auxH1 _; exact cut_le_full F (And.left (Iff.mp (comp_dom G F auxH4) d)) auxH1)); (focus (rename_i auxH8 _ _ _ auxH4 _ auxH2 _ auxH0; exact cut_le_full F (And.left (Iff.mp (comp_dom G F auxH4) d)) auxH0))))
    exact h

instance [F.CutSurj] [G.CutSurj] : (G.comp F).CutSurj where
  cut_surj X d W w := by
    obtain ⟨V, v, rfl⟩ := G.cut_surj d.2 w
    obtain ⟨U, u, rfl⟩ := F.cut_surj d.1 v
    exact ⟨U, u, rfl⟩

instance [F.Embeds] [G.Embeds] : (G.comp F).Embeds where
instance [F.IsEquiv] [G.IsEquiv] : (G.comp F).IsEquiv where

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Maps.TotalReflection
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X Y : C.Ob} {U V : C.Cut} {f g : C.Arr}

theorem arr_injT [F.Faithful] (p : f.Par g) : F.arr f = F.arr g ↔ f = g :=
  F.arr_inj p (F.dom_all _) (F.dom_all _)

theorem arr_surjT [F.Full] {g : D.Arr} (t : (Arr.On (g)  (F.ob X)  (F.ob Y))) :
    ∃ f, ((Arr.On (f)  (X)  (Y))) ∧ F.arr f = g :=
  F.arr_surj (F.dom_all _) (F.dom_all _) t

theorem arr_liftArrT [F.Full] {g} (t : (Arr.On (g)  (F.ob X)  (F.ob Y))) : F.arr (F.liftArr X Y g) = g :=
  F.arr_liftArr (F.dom_all _) (F.dom_all _) t

theorem liftArr_arrT [F.Faithful] (s : (Arr.On (f)  (X)  (Y))) : F.liftArr X Y (F.arr f) = f :=
  F.liftArr_arr (F.dom_all _) (F.dom_all _) s

variable [F.PP]

theorem cut_liftCutT [F.CutSurj] {W} (w : W ≤ (F.ob X).full) : F.cut (F.liftCut X W) = W :=
  F.cut_liftCut (F.dom_all _) w

theorem liftCut_cutT [F.Reflects] (u : U ≤ X.full) : F.liftCut X (F.cut U) = U :=
  F.liftCut_cut (F.dom_all _) u

section
variable [F.CutSurj]

theorem cut_surjT {W : D.Cut} (w : W ≤ (F.ob X).full) : ∃ U, U ≤ X.full ∧ F.cut U = W :=
  F.cut_surj (F.dom_all _) w

end

variable [F.Reflects]

theorem cut_le_cutT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut U ≤ F.cut V ↔ U ≤ V :=
  F.cut_le_cut (F.dom_all _) u v

theorem cut_injT (u : U ≤ X.full) (v : V ≤ X.full) : F.cut U = F.cut V ↔ U = V :=
  F.cut_inj (F.dom_all _) u v

theorem mono_arr_iffT (f : C.Arr) : (F.arr f).Mono ↔ f.Mono :=
  F.mono_arr_iff (F.dom_all _) (F.dom_all _)

theorem epi_arr_iffT (f : C.Arr) : (F.arr f).Epi ↔ f.Epi :=
  F.epi_arr_iff (F.dom_all _) (F.dom_all _)

theorem iso_arr_iffT (f : C.Arr) : (F.arr f).Iso ↔ f.Iso :=
  F.iso_arr_iff (F.dom_all _) (F.dom_all _)

theorem exact_arr_iffT (m : f.tgt = g.src) : Exact (F.arr f) (F.arr g) ↔ Exact f g :=
  F.exact_arr_iff m (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem shortExact_arr_iffT (m : f.tgt = g.src) : ShortExact (F.arr f) (F.arr g) ↔ ShortExact f g :=
  F.shortExact_arr_iff m (F.dom_all _) (F.dom_all _) (F.dom_all _)

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- C03.Coh.Map
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map

theorem reflects_of_full {C D : Sheet} [C.Ab] (F : C.Map D) [F.Total] [F.PP]
    (h : ∀ X, (F.ob X).full = ⊥ → X.full = ⊥) : F.Reflects := by
  have reflect {X : C.Ob} {U : C.Cut} (u : U ≤ X.full) (e : F.cut U = ⊥) : U = ⊥ := by
    rw [← Ob.full_sub_eq_bot u]
    apply h
    have m := F.mono_arrT (X.mono_incl U)
    have eq := m.src_full_eq_bot
    rw [F.src_arr, Ob.src_incl, ← F.cut_imT, Ob.im_incl u] at eq
    exact eq.mpr e
  constructor
  intro X _ U V u v le
  have eq : (X.proj V).map U = ⊥ := by
    apply reflect ((X.proj V).map_le_full U)
    (focus (rewrite [F.cut_mapT]; rotate_left; (focus (rename_i auxH3 _ _ _; exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full X ≤ Ob.full x) (Ob.src_proj X V)) (le_refl (Ob.full X)))))))
    apply le_bot_iff.mp
    apply le_trans ((F.arr (X.proj V)).map_mono le)
    (focus (rewrite [← F.cut_mapT, Ob.map_proj_self, F.cut_bot]; rotate_left; (focus (rename_i auxH3 _ _ _; exact le_trans v (Eq.mpr (congrArg (fun x => Ob.full X ≤ Ob.full x) (Ob.src_proj X V)) (le_refl (Ob.full X))))); with_reducible rfl))
  rwa [Arr.map_eq_bot_iff (by (focus (rename_i auxH3 _ _ _; exact le_trans u (Eq.mpr (congrArg (fun x => Ob.full X ≤ Ob.full x) (Ob.src_proj X V)) (le_refl (Ob.full X)))))), Ob.ker_proj v] at eq

end Conjectures.Bsd.SeedC03.Sheet.Map

namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

section
variable {W V : Coh} (c : W.C.Map V.C) [c.Total] [c.PP]
variable (r : ∀ A, V.r (c.ob A) = W.r A) (d : ∀ A, V.d (c.ob A) = W.d A)
include r d

theorem reflects : c.Reflects := by
  apply c.reflects_of_full
  intro A e
  have t : W.Tor A := by
    rw [Tor, ← r, ← Tor, V.tor_iff, ← V.η.cut_fullT, e, V.η.cut_bot]
  apply t.full_eq_bot
  rw [← d, Coh.d, e, V.charge.zero]

theorem bundle_of_ob {A} (h : V.Bundle (c.ob A)) : W.Bundle A := by
  rw [W.bundle_iff]
  intro U u e
  rw [← Ob.full_sub_eq_bot u]
  have t := (W.tor_sub u).mpr e
  apply t.full_eq_bot
  have b := h.of_mono (c.arr_on (A.incl_on U)) (c.mono_arrT (A.mono_incl U))
  have t' : V.Tor (c.ob (A.sub U)) := (r _).trans t.r_eq
  rw [← d, Coh.d, b.full_eq_bot t', V.charge.zero]

end

namespace Map

variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
variable {A B : W.C.Ob} {U D : W.C.Cut} {f : W.C.Arr} {X Y : W.G.Cut}

theorem r (A) : V.r (F.c.ob A) = W.r A := by
  rw [Coh.r, F.eta_ob, F.rk]
  rfl

instance length_preserving : F.g.LengthPreserving :=
  .of_rk fun X _ => F.rk X

instance reflects_g : F.g.Reflects :=
  F.g.reflects_of_length

instance reflects_c : F.c.Reflects :=
  reflects F.c F.r F.d

theorem preserves : F.c.Preserves W.charge V.charge :=
  Sheet.Map.Preserves.of_obj fun A _ => F.d A

theorem charge (u : U ≤ A.full) : V.charge (F.c.cut U) = W.charge U :=
  F.preserves (by (focus (rename_i auxH1 auxH0; exact Map.dom_all (c F) A))) u

theorem charge_gap (u : U ≤ A.full) (v : D ≤ A.full) :
    V.charge.gap (F.c.cut U) (F.c.cut D) = W.charge.gap U D :=
  F.preserves.gap (by (focus (rename_i auxH1 auxH0; exact Map.dom_all (c F) A))) u v

theorem charge_d1 (u : U ≤ A.full) (v : D ≤ A.full) :
    V.charge.d1 (F.c.cut U) (F.c.cut D) = W.charge.d1 U D :=
  congrArg₂ (· + ·) (F.charge_gap u v) (F.charge_gap v u)

theorem len_cut {A : W.G.Ob} (x : X ≤ A.full) : len (F.g.cut X) = len X :=
  F.g.len_cut (by (focus (rename_i auxH1 auxH0; exact Map.dom_all (g F) A))) x

theorem gap_cut {A : W.G.Ob} (x : X ≤ A.full) (y : Y ≤ A.full) :
    gap (F.g.cut X) (F.g.cut Y) = gap X Y :=
  F.g.gap_cut (by (focus (rename_i auxH1 auxH0; exact Map.dom_all (g F) A))) x y

theorem dist_cut {A : W.G.Ob} (x : X ≤ A.full) (y : Y ≤ A.full) :
    dist (F.g.cut X) (F.g.cut Y) = dist X Y :=
  F.g.dist_cut (by (focus (rename_i auxH1 auxH0; exact Map.dom_all (g F) A))) x y

theorem eta_cut (U) : V.η.cut (F.c.cut U) = F.g.cut (W.η.cut U) := by
  induction U using Cut.induction_sup with
  | single A U u =>
    rw [← Ob.im_incl u, F.c.cut_imT, V.η.cut_imT, F.eta_arr, W.η.cut_imT, F.g.cut_imT]
  | sup U D ih ik =>
    rw [F.c.cut_sup, V.η.cut_sup, ih, ik, W.η.cut_sup, F.g.cut_sup]

theorem tor_iff : V.Tor (F.c.ob A) ↔ W.Tor A := by
  rw [Tor, Tor, F.r]

theorem tor (t : W.Tor A) : V.Tor (F.c.ob A) := F.tor_iff.mpr t

theorem bundle_iff : V.Bundle (F.c.ob A) ↔ W.Bundle A :=
  ⟨bundle_of_ob F.c F.r F.d, F.bundle⟩


theorem saturated_iff (u : U ≤ A.full) :
    V.Saturated (F.c.ob A) (F.c.cut U) ↔ W.Saturated A U := by
  constructor
  · intro h
    refine ⟨u, ?_⟩
    rw [← F.bundle_iff, F.c.ob_quotT u]
    exact h.bundle
  · intro h
    refine ⟨F.c.cut_le_fullT u, ?_⟩
    rw [← F.c.ob_quotT u, F.bundle_iff]
    exact h.bundle

theorem saturated (h : W.Saturated A U) :
    V.Saturated (F.c.ob A) (F.c.cut U) := (F.saturated_iff h.le).mpr h

theorem host (h : W.Host A X) : V.Host (F.c.ob A) (F.g.cut X) := by
  refine ⟨F.bundle h.bundle, ?_⟩
  rw [F.eta_ob]
  exact F.g.cut_le_fullT h.le

theorem reg (h : W.Reg A X) : V.Reg (F.c.ob A) (F.g.cut X) :=
  (F.bundle h.bundle).reg_of_eq (F.c.cut_le_fullT h.sat_le)
    ((F.eta_cut _).trans (congrArg _ h.eta_sat))

theorem cut_sat (h : W.Reg A X) :
    F.c.cut (W.sat A X) = V.sat (F.c.ob A) (F.g.cut X) :=
  ((F.saturated h.saturated).sat_eq (by rw [F.eta_cut, h.eta_sat])).symm

theorem cut_sat_bot (A) : F.c.cut (W.sat A ⊥) = V.sat (F.c.ob A) ⊥ :=
  ((F.saturated (W.saturated_sat_bot A)).sat_eq
    (by rw [F.eta_cut, W.eta_sat_bot, F.g.cut_bot])).symm

theorem deg (h : W.Reg A X) : V.deg (F.c.ob A) (F.g.cut X) = W.deg A X := by
  rw [Coh.deg, ← F.cut_sat h, F.charge h.sat_le, W.charge_sat]

theorem ob_pre (h : W.Reg A X) : F.c.ob (W.pre A X) = V.pre (F.c.ob A) (F.g.cut X) := by
  rw [pre, pre, F.c.ob_subT h.sat_le, F.cut_sat h]

theorem ob_post (h : W.Reg A X) : F.c.ob (W.post A X) = V.post (F.c.ob A) (F.g.cut X) := by
  rw [post, post, F.c.ob_quotT h.sat_le, F.cut_sat h]

theorem arr_inc (h : W.Reg A X) : F.c.arr (W.inc A X) = V.inc (F.c.ob A) (F.g.cut X) := by
  rw [inc, inc, F.c.arr_inclT h.sat_le, F.cut_sat h]

theorem arr_proj (h : W.Reg A X) : F.c.arr (W.proj A X) = V.proj (F.c.ob A) (F.g.cut X) := by
  rw [proj, proj, F.c.arr_projT h.sat_le, F.cut_sat h]

theorem arr_preMap (hf : (Arr.On (f)  (A)  (B))) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr f).map X ≤ Y) :
    F.c.arr (W.preMap f X Y) = V.preMap (F.c.arr f) (F.g.cut X) (F.g.cut Y) := by
  (focus (rewrite [preMap, preMap, F.c.src_arr, F.c.tgt_arr, hf.src, hf.tgt,
    F.c.arr_subMapT (h.map_sat_le k hf l), F.cut_sat h, F.cut_sat k]; rotate_left; exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))); exact le_trans (Reg.sat_le k) (Eq.mpr (congrArg (fun x => Ob.full B ≤ Ob.full x) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B))); with_reducible rfl))

theorem arr_postMap (hf : (Arr.On (f)  (A)  (B))) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr f).map X ≤ Y) :
    F.c.arr (W.postMap f X Y) = V.postMap (F.c.arr f) (F.g.cut X) (F.g.cut Y) := by
  (focus (rewrite [postMap, postMap, F.c.src_arr, F.c.tgt_arr, hf.src, hf.tgt,
    F.c.arr_quotMapT (h.map_sat_le k hf l), F.cut_sat h, F.cut_sat k]; rotate_left; exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => Ob.full A ≤ Ob.full x) (And.left (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full A))); exact le_trans (Reg.sat_le k) (Eq.mpr (congrArg (fun x => Ob.full B ≤ Ob.full x) (And.right (Iff.mp Arr.on_iff hf))) (le_refl (Ob.full B))); with_reducible rfl))

theorem visible (h : W.Visible A X) : V.Visible (F.c.ob A) (F.g.cut X) := by
  refine ⟨F.host h.toHost, ?_⟩
  have cont := (F.g.lipschitzOn_cut (F.g.dom_all (W.η.ob A))).continuousOn
  let s := {Y | W.Reg A Y}
  have c : ContinuousWithinAt F.g.cut s X :=
    (cont X h.le).mono (fun _ (u : W.Reg A _) => u.le)
  exact c.mem_closure h.mem_closure (fun _ u => F.reg u)

variable {p : W.G.Arr}

theorem eta_arr_lift (h : W.Integral A B p) :
    V.η.arr (F.c.arr (W.lift A B p)) = F.g.arr p := by
  rw [F.eta_arr, h.eta_lift]

theorem integral (h : W.Integral A B p) :
    V.Integral (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  V.integral (F.bundle h.left) (F.bundle h.right) (by (focus (rename_i auxH1 auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Map.src_arr (c F) (lift W A B p)) (congrArg (fun x => (c F).5 x) (src_lift W A B p)), Eq.trans (Map.tgt_arr (c F) (lift W A B p)) (congrArg (fun x => (c F).5 x) (tgt_lift W A B p))⟩))) (F.eta_arr_lift h)

theorem arr_lift (h : W.Integral A B p) :
    F.c.arr (W.lift A B p) = V.lift (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  (V.lift_eq (F.bundle h.left) (F.bundle h.right) (by (focus (rename_i auxH1 auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Map.src_arr (c F) (lift W A B p)) (congrArg (fun x => (c F).5 x) (src_lift W A B p)), Eq.trans (Map.tgt_arr (c F) (lift W A B p)) (congrArg (fun x => (c F).5 x) (tgt_lift W A B p))⟩))) (F.eta_arr_lift h)).symm

theorem isom (h : W.Isom A B p) :
    V.Isom (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  V.isom (F.bundle h.left) (by (focus (rename_i auxH1 auxH0; exact Iff.mpr Arr.on_iff ⟨Eq.trans (Map.src_arr (c F) (lift W A B p)) (congrArg (fun x => (c F).5 x) (src_lift W A B p)), Eq.trans (Map.tgt_arr (c F) (lift W A B p)) (congrArg (fun x => (c F).5 x) (tgt_lift W A B p))⟩))) (F.c.iso_arrT h.iso_lift)
    (F.eta_arr_lift h.toIntegral)

theorem below (h : W.Below A B) : V.Below (F.c.ob A) (F.c.ob B) := by
  refine ⟨?_⟩
  rw [F.eta_ob, ← F.g.arr_idT]
  exact F.integral h.toIntegral

theorem arr_incl (h : W.Below A B) :
    F.c.arr (W.incl A B) = V.incl (F.c.ob A) (F.c.ob B) := by
  rw [incl, incl, F.arr_lift h.toIntegral, F.g.arr_idT, F.eta_ob]

theorem ob_transport (a : W.Bundle A) (s : p.src = W.η.ob A) (i : p.Iso) :
    F.c.ob (W.transport A p) = V.transport (F.c.ob A) (F.g.arr p) :=
  (F.isom (W.transport_isom a s i)).transport_eq.symm

theorem eta_on (h : (Arr.On (p)  (W.η.ob A)  (W.η.ob B))) :
    (Arr.On (F.g.arr p)  (V.η.ob (F.c.ob A))  (V.η.ob (F.c.ob B))) := by
  rw [F.eta_ob, F.eta_ob]
  exact F.g.arr_on h

theorem rational (h : W.Rational A B p) :
    V.Rational (F.c.ob A) (F.c.ob B) (F.g.arr p) := by
  refine ⟨F.bundle h.left, F.bundle h.right, F.eta_on h.on, ?_⟩
  rw [← F.c.ob_plusT, ← F.g.cut_graphT]
  exact F.reg h.graph

theorem pole (h : W.Rational A B p) :
    V.pole (F.c.ob A) (F.c.ob B) (F.g.arr p) = W.pole A B p := by
  rw [Coh.pole, Coh.pole, F.d, ← F.c.ob_plusT, ← F.g.cut_graphT, F.deg h.graph]

theorem ob_domain (h : W.Rational A B p) :
    F.c.ob (W.domain A B p) = V.domain (F.c.ob A) (F.c.ob B) (F.g.arr p) := by
  have s := h.graph.sat_le
  (focus (rewrite [domain, domain, F.c.ob_subT, F.c.cut_mapT,
    F.cut_sat h.graph, F.c.arr_fstT, F.c.ob_plusT, F.g.cut_graphT]; rotate_left; exact le_trans s (Eq.mpr (congrArg (fun x => Ob.full (HasPlus.plus A B) ≤ Ob.full x) (Ob.src_fst A B)) (le_refl (Ob.full (HasPlus.plus A B)))); exact le_trans (Arr.map_le_full (Ob.fst A B) (sat W (HasPlus.plus A B) (Arr.graph p))) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full A) (Ob.tgt_fst A B)) (le_refl (Ob.full A))); with_reducible rfl))

theorem comm (h : W.Comm A B) : V.Comm (F.c.ob A) (F.c.ob B) := by
  refine ⟨?_⟩
  rw [F.eta_ob, ← F.g.arr_idT]
  exact F.rational h.toRational

theorem formGap (h : W.Comm A B) :
    V.formGap (F.c.ob A) (F.c.ob B) = W.formGap A B := by
  rw [Coh.formGap, Coh.formGap, F.eta_ob, ← F.g.arr_idT, F.pole h.toRational]

theorem ob_band (h : W.Below A B) :
    F.c.ob (W.band A B) = V.band (F.c.ob A) (F.c.ob B) := by
  (focus (rewrite [band, band, F.c.ob_quotT, F.c.cut_imT, F.arr_incl h]; rotate_left; exact le_trans (Arr.im_le_full (incl W A B)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (tgt_incl_bundle W A B)) (le_refl (Ob.full B))); with_reducible rfl))

theorem arr_bandProj (h : W.Below A B) :
    F.c.arr (W.bandProj A B) = V.bandProj (F.c.ob A) (F.c.ob B) := by
  (focus (rewrite [bandProj, bandProj, F.c.arr_projT, F.c.cut_imT, F.arr_incl h]; rotate_left; exact le_trans (Arr.im_le_full (incl W A B)) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full B) (tgt_incl_bundle W A B)) (le_refl (Ob.full B))); with_reducible rfl))

end Map
end Conjectures.Bsd.SeedC03.Coh
end
-- Hub.Compare.PressureIso
section
namespace Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W V : Coh}
variable {A B : W.C.Ob}

namespace Isom
variable {f : W.G.Arr} {ι : Type*} [Fintype ι] {X : W.G.Cut}

lemma loss_map (h : W.Isom A B f) (p : Pens ι W.G.Cut)
    (hx : X ≤ (W.η.ob A).full) :
    (p.map f.map).loss (f.map X) = p.loss X := by
  have le : X ≤ f.src.full := by rwa [h.on.src]
  unfold Pens.loss
  apply Finset.sum_congr rfl
  intro i _
  change p.w i * (len (f.map X) - len (f.map X ⊓ f.map (p.tgt i))) = _
  rw [← h.iso.mono.map_inf, h.iso.mono.len_map le,
    h.iso.mono.len_map (inf_le_left.trans le)]

lemma score_map (h : W.Isom A B f) (p : Pens ι W.G.Cut) (t : ℝ)
    (hx : W.Reg A X) :
    ((W.D B).penalize (p.map f.map)).score t (f.map X) =
      ((W.D A).penalize p).score t X := by
  change W.deg B (f.map X) - (p.map f.map).loss (f.map X) - t * len (f.map X) = _
  rw [h.deg_map hx, h.loss_map p hx.le, h.iso.mono.len_map (by rw [h.on.src]; exact hx.le)]
  rfl

lemma pObj_map (h : W.Isom A B f) (p : Pens ι W.G.Cut) (t : ℝ)
    (hx : W.Reg A X) :
    (W.D B).pObj (p.map f.map) t (f.map X) = (W.D A).pObj p t X := by
  change W.deg B (f.map X) + t * len (f.map X) - (p.map f.map).loss (f.map X) = _
  rw [h.deg_map hx, h.loss_map p hx.le, h.iso.mono.len_map (by rw [h.on.src]; exact hx.le)]
  rfl

lemma P_map (h : W.Isom A B f) (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).P (p.map f.map) t = (W.D A).P p t := by
  unfold Deg.P Deg.H
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨Y, (hy : W.Reg B Y), rfl⟩
    refine ⟨_, h.inv.reg_map hy, ?_⟩
    rw [← h.score_map p _ (h.inv.reg_map hy),
      ← Arr.map_comp, h.iso.comp_inv, Ob.map_id, h.on.tgt, inf_eq_left.mpr hy.le]
  · rintro _ ⟨X,hx,rfl⟩
    exact ⟨_, h.reg_map hx, h.score_map p _ hx⟩

end Isom

lemma Bundle.P_iso {f : W.C.Arr} (a : W.Bundle A)
    (hf : (Arr.On (f)  (A)  (B))) (i : f.Iso)
    {ι : Type*} [Fintype ι] (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).P (p.map (W.η.arr f).map) t = (W.D A).P p t :=
  (W.isom_eta a hf i).P_map p t

variable [W.Strict] [V.Strict]

def Map.Uniform (F : W.Map V) (A : W.C.Ob) : Prop :=
  ∀ {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ),
    p.Nonneg → (∀ i, p.tgt i ≤ (W.η.ob A).full) →
      (V.D (F.c.ob A)).P (p.map F.g.cut) t = (W.D A).P p t

lemma Map.uniform_of_iso (F : W.Map V) {f : W.C.Arr}
    (a : W.Bundle A) (hf : (Arr.On (f)  (A)  (B))) (i : f.Iso)
    (h : F.Uniform B) : F.Uniform A := by
  intro n p t hp le
  let q := p.map (W.η.arr f).map
  have iso := W.isom_eta a hf i
  have eq :
      (p.map F.g.cut).map (V.η.arr (F.c.arr f)).map = q.map F.g.cut := by
    rw [F.eta_arr]
    refine (show ∀ {f g : Fin n → V.G.Cut}, f = g → (Pens.mk p.w f) = Pens.mk p.w g from fun e => congrArg (Pens.mk p.w) e) (funext fun j => ?_)
    exact (F.g.cut_mapT (f := W.η.arr f) (U := p.tgt j)
      (by rw [iso.on.src]; exact le j)).symm
  have qb (j) : q.tgt j ≤ (W.η.ob B).full := by
    rw [← iso.on.tgt]
    exact Arr.map_le_full _ _
  have hf' : (Arr.On (F.c.arr f)  (F.c.ob A)  (F.c.ob B)) := by
    simp [hf.src,hf.tgt]
  rw [← (F.bundle a).P_iso hf' (F.c.iso_arrT i),
      eq, h q _ hp qb, iso.P_map]

end Conjectures.Bsd.SeedC03.Coh
end
