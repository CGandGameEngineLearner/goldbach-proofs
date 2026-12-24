import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M02_CatCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure
import Conjectures.Bsd.ClosureC08OptimizerTheory.M04_CatExtra
import Conjectures.Bsd.ClosureC08OptimizerTheory.M05_SliceNarrow
import Conjectures.Bsd.ClosureC08OptimizerTheory.M06_SlopeTopo
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07a_PressureCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07b_PressureSliced
import Conjectures.Bsd.ClosureC08OptimizerTheory.M08_GeomPress
import Conjectures.Bsd.ClosureC08OptimizerTheory.M09_ProfileST
import Conjectures.Bsd.ClosureC08OptimizerTheory.M10_Wave

/-!
Auto-ported bundle `M11_Wave` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Ob Arr

variable {C D E : Sheet} (F : C.Map D)
variable {X : C.Ob} {U V : C.Cut} {f i : C.Arr}

 

theorem dom_mono [F.ClosedSub] (m : f.Mono) (d : F.Dom f.tgt) :
    F.Dom f.src := ClosedSub.sub_closed m d
theorem dom_epi [F.ClosedQuot] (e : f.Epi) (d : F.Dom f.src) :
    F.Dom f.tgt := ClosedQuot.quot_closed e d

theorem dom_sub [C.Reg] [F.ClosedSub] (d : F.Dom X) (U) :
    F.Dom (X.sub U) := F.dom_mono (mono_incl X U) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
theorem dom_quot [C.Coker] [F.ClosedQuot] (d : F.Dom X) (U) :
    F.Dom (X.quot U) := F.dom_epi (epi_proj X U) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
theorem dom_cell [C.Ab] [F.ClosedSub] [F.ClosedQuot] (d : F.Dom X) (L H) :
    F.Dom (X.cell L H) := by unfold cell; exact F.dom_quot (F.dom_sub d H) _

instance (priority := 100) [F.Total] : F.ClosedSub where
  sub_closed _ _ := F.dom_all _
instance (priority := 100) [F.Total] : F.ClosedQuot where
  quot_closed _ _ := F.dom_all _

instance [F.ClosedSub] : F.incl.ClosedSub where
  sub_closed := F.dom_mono
instance [F.ClosedQuot] : F.incl.ClosedQuot where
  quot_closed := F.dom_epi

instance (G : D.Map E) [F.MidExact] [F.ClosedSub] [G.ClosedSub] :
    (G.comp F).ClosedSub where
  sub_closed m d := by
    have h := F.dom_mono m d.1
    refine ⟨h, ?_⟩
    simpa only [src_arr] using G.dom_mono (F.mono_arr m h d.1) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

instance (G : D.Map E) [F.MidExact] [F.ClosedQuot] [G.ClosedQuot] :
    (G.comp F).ClosedQuot where
  quot_closed e d := by
    have h := F.dom_epi e d.1
    refine ⟨h, ?_⟩
    simpa only [tgt_arr] using G.dom_epi (F.epi_arr e d.1 h) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

 

theorem arr_into [F.MidExact] (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im)
    (d : F.Dom f.src) (e : F.Dom i.src) (k : F.Dom i.tgt) :
    F.arr (f.into i) = (F.arr f).into (F.arr i) := by
  symm
  apply into_eq (F.mono_arr m e k) (by rw [F.tgt_arr, F.src_arr, Arr.tgt_into])
  focus (rewrite [← arr_comp, comp_into]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact m | exact h | exact F.dom_into d e k | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_outOf [F.MidExact] (m : i.Epi) (s : f.src = i.src) (h : i.ker ≤ f.ker)
    (d : F.Dom i.src) (e : F.Dom i.tgt) (k : F.Dom f.tgt) :
    F.arr (f.outOf i) = (F.arr f).outOf (F.arr i) := by
  symm
  apply outOf_eq (F.epi_arr m d e) (by rw [F.src_arr, Arr.src_outOf, F.tgt_arr])
  focus (rewrite [← arr_comp, outOf_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact m | exact h | exact F.dom_outOf d e k | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

namespace Link
variable {F}

theorem arr_into [F.MidExact] (l m n : F.Link) (hf : (Arr.On (f) (l.src) (n.src)))
    (hi : (Arr.On (i) (m.src) (n.src))) (a : i.Mono) (h : f.im ≤ i.im) :
    l.arr m (f.into i) = (l.arr n f).into (m.arr n i) := by
  symm
  apply into_eq (m.mono_arr n hi a) (by simp [hf.2, hi.2, Link.tgt_arr])
  focus (rewrite [← arr_comp, comp_into]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_outOf [F.MidExact] (l m n : F.Link) (hf : (Arr.On (f) (n.src) (m.src)))
    (hi : (Arr.On (i) (n.src) (l.src))) (a : i.Epi) (h : i.ker ≤ f.ker) :
    l.arr m (f.outOf i) = (n.arr m f).outOf (n.arr l i) := by
  symm
  apply outOf_eq (n.epi_arr l hi a) (by simp [hf.1, hi.1, Link.src_arr])
  focus (rewrite [← arr_comp, outOf_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

 

variable {j : D.Arr}

theorem exists_link_mono_of (l : F.Link) (t : i.tgt = l.src) (t' : j.tgt = l.tgt)
    (a : (F.arr i).Mono) (b : j.Mono) (h : l.iso.map (F.arr i).im = j.im)
    (d : F.Dom i.src) : ∃ m : F.Link, m.src = i.src ∧ m.tgt = j.src ∧ m.arr l i = j := by
  rw [← im_comp] at h
  refine ⟨⟨i.src, j.src, d, _, ?_, iso_into (l.isIso.mono.comp a (by rw [l.src_iso, F.tgt_arr, t])) b (by rw [Arr.tgt_comp, l.tgt_iso, t']) h⟩, rfl, rfl, ?_⟩
  · exact ⟨by simp [F.src_arr], by simp [t', l.tgt_iso]⟩
  · exact arr_eq _ _ rfl rfl (comp_into b (by simp [t', l.tgt_iso]) h.le)

theorem exists_link_epi_of (l : F.Link) (s : i.src = l.src) (s' : j.src = l.tgt)
    (a : (F.arr i).Epi) (b : j.Epi) (h : l.iso.map (F.arr i).ker = j.ker)
    (d : F.Dom i.tgt) : ∃ m : F.Link, m.src = i.tgt ∧ m.tgt = j.tgt ∧ l.arr m i = j := by
  have h' : ((Arr.comp (j) (l.iso))).ker = (F.arr i).ker := by
    rw [ker_comp (by rw [s', l.tgt_iso]), ← h, l.isIso.mono.comap_map (by rw [l.src_iso, ← s, ← F.src_arr]; exact Arr.ker_le_full _)]
  refine ⟨⟨i.tgt, j.tgt, d, _, ?_, iso_outOf (b.comp l.isIso.epi (by rw [s', l.tgt_iso])) a (by rw [Arr.src_comp, l.src_iso, F.src_arr, s]) h'⟩, rfl, rfl, ?_⟩
  · exact ⟨by simp [F.tgt_arr], by simp [s', l.tgt_iso]⟩
  · exact arr_eq _ _ s s' (outOf_comp a (by simp [s, l.src_iso]) h'.ge).symm

variable [F.PP]

theorem exists_link_mono (l : F.Link) (t : i.tgt = l.src) (t' : j.tgt = l.tgt)
    (a : i.Mono) (b : j.Mono) (h : l.cut i.im = j.im)
    (d : F.Dom i.src) : ∃ m : F.Link, m.src = i.src ∧ m.tgt = j.src ∧ m.arr l i = j := by
  rw [cut_eq l (t ▸ i.im_le_full), F.cut_im d (t.symm ▸ l.dom)] at h
  exact l.exists_link_mono_of t t' (F.mono_arr a d (t.symm ▸ l.dom)) b h d

theorem exists_link_epi (l : F.Link) (s : i.src = l.src) (s' : j.src = l.tgt)
    (a : i.Epi) (b : j.Epi) (h : l.cut i.ker = j.ker)
    (d : F.Dom i.tgt) : ∃ m : F.Link, m.src = i.tgt ∧ m.tgt = j.tgt ∧ l.arr m i = j := by
  rw [cut_eq l (s ▸ i.ker_le_full), F.cut_ker (s.symm ▸ l.dom) d] at h
  exact l.exists_link_epi_of s s' (F.epi_arr a (s.symm ▸ l.dom) d) b h d

section
variable [C.Reg] [D.Reg]

 
def sub (l : F.Link) (U : C.Cut) : F.Link :=
  Classical.epsilon fun m => m.src = l.src.sub U ∧ m.tgt = l.tgt.sub (l.cut U) ∧
    m.arr l (l.src.incl U) = l.tgt.incl (l.cut U)

private theorem sub_spec (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).src = l.src.sub U ∧ (l.sub U).tgt = l.tgt.sub (l.cut U) ∧
    (l.sub U).arr l (l.src.incl U) = l.tgt.incl (l.cut U) := by
  unfold sub
  have h := l.exists_link_mono (i := l.src.incl U) (j := l.tgt.incl (l.cut U))
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    (by focus (rewrite [im_incl_inf, cut_inf_src, im_incl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact l.cut_le_full U | (simp_all [Arr.on_iff, Arr.par_iff]; done))))) (by simp [d])
  rw [src_incl, src_incl] at h
  exact Classical.epsilon_spec h

@[simp] theorem src_sub (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).src = l.src.sub U := (l.sub_spec d).1
@[simp] theorem tgt_sub (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).tgt = l.tgt.sub (l.cut U) := (l.sub_spec d).2.1

theorem arr_incl (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).arr l (l.src.incl U) = l.tgt.incl (l.cut U) := (l.sub_spec d).2.2

theorem arr_incl_of (l : F.Link) (h : X = l.src) (d : F.Dom (X.sub U)) :
    (l.sub U).arr l (X.incl U) = l.tgt.incl (l.cut U) := by
  subst X
  exact l.arr_incl d

theorem eq_sub {l m : F.Link} (h : m.src = l.src.sub U)
    (e : m.arr l (l.src.incl U) = l.tgt.incl (l.cut U)) : m = (l.sub U) := by
  have d := h ▸ m.dom
  exact ext_mono (h.trans (l.src_sub d).symm) (e.trans (l.arr_incl d).symm) (by rw [l.arr_incl d]; exact Ob.mono_incl ..)

@[simp] theorem sub_inf (l : F.Link) (U : C.Cut) :
    l.sub (U ⊓ l.src.full) = l.sub U := by
  unfold sub
  rw [Ob.sub_inf, incl_inf, cut_inf_src]

end

section
variable [C.Coker] [D.Coker]

 
def quot (l : F.Link) (U : C.Cut) : F.Link :=
  Classical.epsilon fun m => m.src = l.src.quot U ∧ m.tgt = l.tgt.quot (l.cut U) ∧
    l.arr m (l.src.proj U) = l.tgt.proj (l.cut U)

private theorem quot_spec (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).src = l.src.quot U ∧ (l.quot U).tgt = l.tgt.quot (l.cut U) ∧
    l.arr (l.quot U) (l.src.proj U) = l.tgt.proj (l.cut U) := by
  unfold quot
  have h := l.exists_link_epi (i := l.src.proj U) (j := l.tgt.proj (l.cut U))
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    (by focus (rewrite [ker_proj_inf, cut_inf_src, ker_proj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact l.cut_le_full U | (simp_all [Arr.on_iff, Arr.par_iff]; done))))) (by simp [d])
  rw [tgt_proj, tgt_proj] at h
  exact Classical.epsilon_spec h

@[simp] theorem src_quot (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).src = l.src.quot U := (l.quot_spec d).1
@[simp] theorem tgt_quot (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).tgt = l.tgt.quot (l.cut U) := (l.quot_spec d).2.1

theorem arr_proj (l : F.Link) (d : F.Dom (l.src.quot U)) :
    l.arr (l.quot U) (l.src.proj U) = l.tgt.proj (l.cut U) := (l.quot_spec d).2.2

theorem arr_proj_of (l : F.Link) (h : X = l.src) (d : F.Dom (X.quot U)) :
    l.arr (l.quot U) (X.proj U) = l.tgt.proj (l.cut U) := by
  subst X
  exact l.arr_proj d

theorem eq_quot {l m : F.Link} (h : m.src = l.src.quot U)
    (e : l.arr m (l.src.proj U) = l.tgt.proj (l.cut U)) : m = (l.quot U) := by
  have d := h ▸ m.dom
  exact ext_epi (h.trans (l.src_quot d).symm) (by rw [Ob.tgt_proj, l.src_quot d]) (e.trans (l.arr_proj d).symm) (by rw [l.arr_proj d]; exact Ob.epi_proj ..)

@[simp] theorem quot_inf (l : F.Link) (U : C.Cut) :
    l.quot (U ⊓ l.src.full) = l.quot U := by
  unfold quot
  rw [Ob.quot_inf, proj_inf, cut_inf_src]

end

theorem arr_subMap [C.Reg] [D.Reg] (l m : F.Link)
    (t : (Arr.On (f) (l.src) (m.src))) (h : f.map U ≤ V)
    (d : F.Dom (l.src.sub U)) (e : F.Dom (m.src.sub V)) :
    (l.sub U).arr (m.sub V) (f.subMap U V) = (l.arr m f).subMap (l.cut U) (m.cut V) := by
  symm
  apply subMap_eq (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [tgt_arr, src_arr, ← arr_incl, ← arr_incl, ← arr_comp, ← arr_comp, t.incl_subMap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_quotMap [C.Coker] [D.Coker] (l m : F.Link)
    (t : (Arr.On (f) (l.src) (m.src))) (h : f.map U ≤ V)
    (d : F.Dom (l.src.quot U)) (e : F.Dom (m.src.quot V)) :
    (l.quot U).arr (m.quot V) (f.quotMap U V) = (l.arr m f).quotMap (l.cut U) (m.cut V) := by
  symm
  apply quotMap_eq (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [src_arr, tgt_arr, ← arr_proj, ← arr_proj, ← arr_comp, ← arr_comp, t.quotMap_proj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cmp_sub [C.Reg] [D.Reg] (l m : F.Link)
    (h : l.src = m.src) (d : F.Dom (l.src.sub U)) :
    (l.sub U).cmp (m.sub U) = (l.cmp m).subMap (l.cut U) (m.cut U) := by
  have e : F.Dom (m.src.sub U) := h ▸ d
  focus (rewrite [← arr_id_cmp (X := l.src.sub U), ← subMap_id,
    arr_subMap _ _ _ (by rw [map_id]; exact inf_le_left) d e, arr_id_cmp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem cmp_quot [C.Coker] [D.Coker] (l m : F.Link)
    (h : l.src = m.src) (d : F.Dom (l.src.quot U)) :
    (l.quot U).cmp (m.quot U) = (l.cmp m).quotMap (l.cut U) (m.cut U) := by
  have e : F.Dom (m.src.quot U) := h ▸ d
  focus (rewrite [← arr_id_cmp (X := l.src.quot U), ← quotMap_id,
    arr_quotMap _ _ _ (by rw [map_id]; exact inf_le_left) d e, arr_id_cmp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

section
variable [C.Ab] [D.Ab] {L H : C.Cut}

def cell (l : F.Link) (L H : C.Cut) : F.Link :=
  (l.sub H).quot ((l.src.incl H).comap L)

@[simp] theorem src_cell (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.cell L H).src = l.src.cell L H := by
  unfold Ob.cell at *
  focus (rewrite [cell, src_quot, src_sub]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem tgt_cell (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.cell L H).tgt = l.tgt.cell (l.cut L) (l.cut H) := by
  unfold Ob.cell at *
  focus (rewrite [cell, tgt_quot, tgt_sub, cut_comap _ l, arr_incl]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_cls (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.sub H).arr (l.cell L H) (l.src.cls L H) = l.tgt.cls (l.cut L) (l.cut H) := by
  unfold Ob.cell at e
  focus (rewrite [cell, cls, arr_proj_of, tgt_sub, cut_comap _ l, arr_incl, cls]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

end Link

 

variable [F.PP]

section
variable [C.Reg] [D.Reg] [F.StrictSub]

theorem arr_incl (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.arr (X.incl U) = (F.ob X).incl (F.cut U) := StrictSub.incl X U d e u

theorem ob_sub (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.ob (X.sub U) = (F.ob X).sub (F.cut U) := by
  simpa using congrArg Arr.src (F.arr_incl d e u)

theorem link_sub (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.link (X.sub U) = (F.link X).sub U := by
  apply Link.eq_sub (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [src_link, link_arr, arr_incl, tgt_link, link_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance (G : D.Map E) [E.Reg] [G.PP] [G.StrictSub] :
    (G.comp F).StrictSub where
  incl _ _ d e u := by
    have s := e.2
    rw [F.ob_sub d.1 e.1 u] at s
    have hcu := F.cut_le_full d.1 u
    focus (rewrite [comp_arr, F.arr_incl, G.arr_incl, comp_ob, comp_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact hcu | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

instance (P : C.Ob → Prop) [AdditiveDomain P] [C.Reg] :
    (inclusion P).StrictSub where
  incl _ _ _ _ _ := rfl

section
variable [C.Coker] [D.Coker] [F.StrictQuot]

theorem arr_proj (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.arr (X.proj U) = (F.ob X).proj (F.cut U) := StrictQuot.proj X U d e u

theorem ob_quot (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.ob (X.quot U) = (F.ob X).quot (F.cut U) := by
  simpa using congrArg Arr.tgt (F.arr_proj d e u)

theorem link_quot (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.link (X.quot U) = (F.link X).quot U := by
  apply Link.eq_quot (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [src_link, link_arr, arr_proj, tgt_link, link_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

instance (G : D.Map E) [E.Coker] [G.PP] [G.StrictQuot] :
    (G.comp F).StrictQuot where
  proj _ _ d e u := by
    have s := e.2
    rw [F.ob_quot d.1 e.1 u] at s
    have hcu := F.cut_le_full d.1 u
    focus (rewrite [comp_arr, F.arr_proj, G.arr_proj, comp_ob, comp_cut]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact hcu | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

instance (P : C.Ob → Prop) [AdditiveDomain P] [C.Coker] :
    (inclusion P).StrictQuot where
  proj _ _ _ _ _ := rfl

theorem arr_subMap [C.Reg] [D.Reg] [F.StrictSub] (h : f.map U ≤ V)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (s : F.Dom (f.src.sub U)) (t : F.Dom (f.tgt.sub V))
    (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) := by
  symm
  apply subMap_eq (by rw [F.tgt_arr, Arr.tgt_subMap, F.ob_sub e t v, F.tgt_arr])
  focus (rewrite [tgt_arr, src_arr, ← arr_incl, ← arr_incl, ← arr_comp, ← arr_comp, incl_subMap]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_quotMap [C.Coker] [D.Coker] [F.StrictQuot] (h : f.map U ≤ V)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (s : F.Dom (f.src.quot U)) (t : F.Dom (f.tgt.quot V))
    (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) := by
  symm
  apply quotMap_eq (by rw [F.src_arr, Arr.src_quotMap, F.ob_quot d s u, F.src_arr])
  focus (rewrite [src_arr, tgt_arr, ← arr_proj, ← arr_proj, ← arr_comp, ← arr_comp, quotMap_proj]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

section
variable [C.Ab] [D.Ab] [F.StrictSub] [F.StrictQuot]

theorem arr_cls (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (u : U ≤ X.full) (v : V ≤ X.full) :
    F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) := by
  unfold Ob.cell at k
  focus (rewrite [cls, arr_proj, ob_sub, cut_comap, arr_incl, cls]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact Arr.comap_le_full _ _ | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ob_cell (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (u : U ≤ X.full) (v : V ≤ X.full) :
    F.ob (X.cell U V) = (F.ob X).cell (F.cut U) (F.cut V) := by
  simpa using congrArg Arr.tgt (F.arr_cls d e k u v)

theorem link_cell (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (v : V ≤ X.full) :
    F.link (X.cell U V) = (F.link X).cell U V := by
  unfold Ob.cell at k
  focus (rewrite [Ob.cell, link_quot, link_sub, Link.cell, src_link]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact Arr.comap_le_full _ _ | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X : C.Ob} {U V : C.Cut} {f i : C.Arr}

theorem arr_intoT [F.MidExact] (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    F.arr (f.into i) = (F.arr f).into (F.arr i) :=
  F.arr_into m t h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_outOfT [F.MidExact] (m : i.Epi) (s : f.src = i.src) (h : i.ker ≤ f.ker) :
    F.arr (f.outOf i) = (F.arr f).outOf (F.arr i) :=
  F.arr_outOf m s h (F.dom_all _) (F.dom_all _) (F.dom_all _)

variable [F.PP]

section
variable [C.Reg] [D.Reg] [F.StrictSub]

theorem arr_inclT (u : U ≤ X.full) : F.arr (X.incl U) = (F.ob X).incl (F.cut U) :=
  F.arr_incl (F.dom_all _) (F.dom_all _) u

theorem ob_subT (u : U ≤ X.full) : F.ob (X.sub U) = (F.ob X).sub (F.cut U) :=
  F.ob_sub (F.dom_all _) (F.dom_all _) u

theorem link_subT (u : U ≤ X.full) : F.link (X.sub U) = (F.link X).sub U :=
  F.link_sub (F.dom_all _) (F.dom_all _) u

end

section
variable [C.Coker] [D.Coker] [F.StrictQuot]

theorem arr_projT (u : U ≤ X.full) : F.arr (X.proj U) = (F.ob X).proj (F.cut U) :=
  F.arr_proj (F.dom_all _) (F.dom_all _) u

theorem ob_quotT (u : U ≤ X.full) : F.ob (X.quot U) = (F.ob X).quot (F.cut U) :=
  F.ob_quot (F.dom_all _) (F.dom_all _) u

theorem link_quotT (u : U ≤ X.full) : F.link (X.quot U) = (F.link X).quot U :=
  F.link_quot (F.dom_all _) (F.dom_all _) u

end

theorem arr_subMapT [C.Reg] [D.Reg] [F.StrictSub] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) :=
  F.arr_subMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem arr_quotMapT [C.Coker] [D.Coker] [F.StrictQuot] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) :=
  F.arr_quotMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

variable [C.Ab] [D.Ab] [F.StrictSub] [F.StrictQuot]

theorem arr_clsT (u : U ≤ X.full) (v : V ≤ X.full) :
    F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) :=
  F.arr_cls (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem ob_cellT (u : U ≤ X.full) (v : V ≤ X.full) :
    F.ob (X.cell U V) = (F.ob X).cell (F.cut U) (F.cut V) :=
  F.ob_cell (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem link_cellT (U : C.Cut) (v : V ≤ X.full) : F.link (X.cell U V) = (F.link X).cell U V :=
  F.link_cell (F.dom_all _) (F.dom_all _) (F.dom_all _) v

end Conjectures.Bsd.SeedC03.Sheet.Map

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

@[simp] theorem src_inc (A X) : (W.inc A X).src = W.pre A X :=
  A.src_incl _

@[simp] theorem tgt_inc (A X) : (W.inc A X).tgt = A :=
  A.tgt_incl _

@[simp] theorem src_proj (A X) : (W.proj A X).src = A :=
  A.src_proj _

@[simp] theorem tgt_proj (A X) : (W.proj A X).tgt = W.post A X :=
  A.tgt_proj _

theorem inc_on (A X) : (Arr.On (W.inc A X) (W.pre A X) (A)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem proj_on (A X) : (Arr.On (W.proj A X) (A) (W.post A X)) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem shortExact (A X) : ShortExact (W.inc A X) (W.proj A X) :=
  A.shortExact _

@[simp] theorem mono_inc (A X) : (W.inc A X).Mono :=
  A.mono_incl _

@[simp] theorem epi_proj (A X) : (W.proj A X).Epi :=
  A.epi_proj _

theorem Bundle.pre {W : Coh} {A} (h : W.Bundle A) (X) :
    W.Bundle (W.pre A X) := h.sub _

namespace Reg
variable {W} (h : W.Reg A X)
include h

theorem im_inc : (W.inc A X).im = W.sat A X :=
  Ob.im_incl h.sat_le

theorem ker_proj : (W.proj A X).ker = W.sat A X :=
  Ob.ker_proj h.sat_le

theorem saturated_inc : W.Saturated A (W.inc A X).im := by
  rw [h.im_inc]; exact h.saturated

theorem bundle_pre : W.Bundle (W.pre A X) :=
  h.bundle.pre X

theorem bundle_post : W.Bundle (W.post A X) :=
  h.saturated.bundle

theorem d_pre : W.d (W.pre A X) = W.deg A X :=
  W.d_sub h.sat_le

theorem d_post : W.d (W.post A X) = W.d A - W.deg A X :=
  W.d_quot h.sat_le

theorem r_pre : W.r (W.pre A X) = len X := by
  rw [pre, W.r_sub h.sat_le, h.eta_sat]

theorem r_post : W.r (W.post A X) = W.r A - len X := by
  rw [post, W.r_quot h.sat_le, h.eta_sat]

variable [W.Strict]

theorem eta_pre :
    W.η.ob (W.pre A X) = (W.η.ob A).sub X := by
  rw [pre, W.η.ob_subT h.sat_le, h.eta_sat]

theorem eta_post :
    W.η.ob (W.post A X) = (W.η.ob A).quot X := by
  rw [post, W.η.ob_quotT h.sat_le, h.eta_sat]

theorem eta_inc :
    W.η.arr (W.inc A X) = (W.η.ob A).incl X := by
  rw [inc, W.η.arr_inclT h.sat_le, h.eta_sat]

theorem eta_proj :
    W.η.arr (W.proj A X) = (W.η.ob A).proj X := by
  rw [proj, W.η.arr_projT h.sat_le, h.eta_sat]

 

theorem reg_incl_map (k : W.Reg (W.pre A X) Y) :
    W.Reg A (((W.η.ob A).incl X).map Y) := by
  rw [← h.eta_inc]
  exact k.map h.bundle (W.inc_on A X)

theorem reg_incl_comap (k : W.Reg A Y) :
    W.Reg (W.pre A X) (((W.η.ob A).incl X).comap Y) := by
  rw [← h.eta_inc]
  exact k.comap h.bundle_pre (W.inc_on A X)

theorem sat_incl_map (k : W.Reg (W.pre A X) Y) :
    W.sat A (((W.η.ob A).incl X).map Y) = (W.inc A X).map (W.sat (W.pre A X) Y) := by
  rw [← h.eta_inc]
  exact k.sat_map_of_mono (W.inc_on A X) (W.mono_inc ..) h.saturated_inc

theorem sat_incl_comap (k : W.Reg A Y) :
    W.sat (W.pre A X) (((W.η.ob A).incl X).comap Y) = (W.inc A X).comap (W.sat A Y) := by
  rw [← h.eta_inc]
  exact k.sat_comap (W.inc_on A X)

theorem deg_incl_map (k : W.Reg (W.pre A X) Y) :
    W.deg A (((W.η.ob A).incl X).map Y) = W.deg (W.pre A X) Y := by
  rw [← h.eta_inc]
  exact k.deg_map_of_mono (W.inc_on A X) (W.mono_inc ..) h.saturated_inc

theorem deg_incl_comap_inf (k : W.Reg A Y) :
    W.deg (W.pre A X) (((W.η.ob A).incl X).comap Y) = W.deg A (X ⊓ Y) := by
  rw [← h.deg_incl_map (h.reg_incl_comap k), Arr.map_comap, Ob.im_incl h.le]

theorem deg_incl_comap (k : W.Reg A Y) (l : Y ≤ X) :
    W.deg (W.pre A X) (((W.η.ob A).incl X).comap Y) = W.deg A Y := by
  rw [h.deg_incl_comap_inf k, inf_eq_right.mpr l]

theorem le_pre (k : W.Reg (W.pre A X) Y) : Y ≤ ((W.η.ob A).sub X).full := by
  rw [← h.eta_pre]
  exact k.le

theorem reg_incl_map_iff (y : Y ≤ ((W.η.ob A).sub X).full) :
    W.Reg A (((W.η.ob A).incl X).map Y) ↔ W.Reg (W.pre A X) Y := by
  refine ⟨fun k => ?_, h.reg_incl_map⟩
  have := h.reg_incl_comap k
  rwa [((W.η.ob A).mono_incl X).comap_map (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))] at this

theorem reg_incl_comap_iff (l : Y ≤ X) :
    W.Reg (W.pre A X) (((W.η.ob A).incl X).comap Y) ↔ W.Reg A Y := by
  refine ⟨fun k => ?_, h.reg_incl_comap⟩
  have := h.reg_incl_map k
  rwa [Arr.map_comap, Ob.im_incl h.le, inf_eq_right.mpr l] at this

 

theorem reg_proj_map (k : W.Reg A Y) :
    W.Reg (W.post A X) (((W.η.ob A).proj X).map Y) := by
  rw [← h.eta_proj]
  exact k.map h.bundle_post (W.proj_on A X)

theorem reg_proj_comap (k : W.Reg (W.post A X) Y) :
    W.Reg A (((W.η.ob A).proj X).comap Y) := by
  rw [← h.eta_proj]
  exact k.comap h.bundle (W.proj_on A X)

theorem sat_proj_map (k : W.Reg A Y) (l : X ≤ Y) :
    W.sat (W.post A X) (((W.η.ob A).proj X).map Y) = (W.proj A X).map (W.sat A Y) := by
  rw [← h.eta_proj]
  apply k.sat_map_of_epi (W.proj_on A X) (W.epi_proj ..)
  rwa [h.eta_proj, Ob.ker_proj h.le]

theorem sat_proj_comap (k : W.Reg (W.post A X) Y) :
    W.sat A (((W.η.ob A).proj X).comap Y) = (W.proj A X).comap (W.sat (W.post A X) Y) := by
  rw [← h.eta_proj]
  exact k.sat_comap (W.proj_on A X)

theorem deg_proj_comap (k : W.Reg (W.post A X) Y) :
    W.deg A (((W.η.ob A).proj X).comap Y) = W.deg A X + W.deg (W.post A X) Y := by
  rw [← h.eta_proj, k.deg_comap_of_epi (W.proj_on A X) (W.epi_proj ..),
    h.ker_proj, W.charge_sat, add_comm]

theorem deg_proj_map_sup (k : W.Reg A Y) :
    W.deg (W.post A X) (((W.η.ob A).proj X).map Y) = W.deg A (X ⊔ Y) - W.deg A X := by
  rw [eq_sub_iff_add_eq, add_comm, ← h.deg_proj_comap (h.reg_proj_map k), Arr.comap_map,
    Ob.ker_proj h.le, Ob.src_proj, inf_eq_left.mpr k.le]

theorem deg_proj_map (k : W.Reg A Y) (l : X ≤ Y) :
    W.deg (W.post A X) (((W.η.ob A).proj X).map Y) = W.deg A Y - W.deg A X := by
  rw [h.deg_proj_map_sup k, sup_eq_right.mpr l]

theorem le_post (k : W.Reg (W.post A X) Y) : Y ≤ ((W.η.ob A).quot X).full := by
  rw [← h.eta_post]
  exact k.le

theorem reg_proj_comap_iff (y : Y ≤ ((W.η.ob A).quot X).full) :
    W.Reg A (((W.η.ob A).proj X).comap Y) ↔ W.Reg (W.post A X) Y := by
  refine ⟨fun k => ?_, h.reg_proj_comap⟩
  have := h.reg_proj_map k
  rwa [((W.η.ob A).epi_proj X).map_comap (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))] at this

theorem reg_proj_map_iff (l : X ≤ Y) (y : Y ≤ (W.η.ob A).full) :
    W.Reg (W.post A X) (((W.η.ob A).proj X).map Y) ↔ W.Reg A Y := by
  refine ⟨fun k => ?_, h.reg_proj_map⟩
  have := h.reg_proj_comap k
  rwa [Arr.comap_map, Ob.ker_proj h.le, Ob.src_proj, inf_eq_left.mpr y,
    sup_eq_right.mpr l] at this

end Reg

 

section
variable [W.Strict]

theorem pre_full (A) : W.pre A (W.η.ob A).full = A := by
  rw [pre, sat_full, Ob.sub_full]

theorem post_full (A) : W.post A (W.η.ob A).full = 0 := by
  rw [post, sat_full, Ob.quot_full]

theorem inc_full (A) : W.inc A (W.η.ob A).full = A.id := by
  rw [inc, sat_full, Ob.incl_full]

theorem proj_full (A) : W.proj A (W.η.ob A).full = A.zero 0 := by
  rw [proj, sat_full, Ob.proj_full]

namespace Bundle
variable {W}

theorem pre_bot (a : W.Bundle A) : W.pre A ⊥ = 0 := by
  rw [Coh.pre, a.sat_bot, Ob.sub_bot]

theorem post_bot (a : W.Bundle A) : W.post A ⊥ = A := by
  rw [post, a.sat_bot, Ob.quot_bot]

theorem inc_bot (a : W.Bundle A) : W.inc A ⊥ = (0 : W.C.Ob).zero A := by
  rw [inc, a.sat_bot, Ob.incl_bot]

theorem proj_bot (a : W.Bundle A) : W.proj A ⊥ = A.id := by
  rw [proj, a.sat_bot, Ob.proj_bot]

end Bundle
end

 

noncomputable def preMap (f : W.C.Arr) (X Y : W.G.Cut) : W.C.Arr :=
  f.subMap (W.sat f.src X) (W.sat f.tgt Y)

noncomputable def postMap (f : W.C.Arr) (X Y : W.G.Cut) : W.C.Arr :=
  f.quotMap (W.sat f.src X) (W.sat f.tgt Y)

@[simp] theorem src_preMap (f X Y) : (W.preMap f X Y).src = W.pre f.src X :=
  f.src_subMap ..

@[simp] theorem tgt_preMap (f X Y) : (W.preMap f X Y).tgt = W.pre f.tgt Y :=
  f.tgt_subMap ..

@[simp] theorem src_postMap (f X Y) : (W.postMap f X Y).src = W.post f.src X :=
  f.src_quotMap ..

@[simp] theorem tgt_postMap (f X Y) : (W.postMap f X Y).tgt = W.post f.tgt Y :=
  f.tgt_quotMap ..

theorem preMap_on (hf : (Arr.On (f) (A) (B))) (X Y) : (Arr.On (W.preMap f X Y) (W.pre A X) (W.pre B Y)) :=
  by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

theorem postMap_on (hf : (Arr.On (f) (A) (B))) (X Y) : (Arr.On (W.postMap f X Y) (W.post A X) (W.post B Y)) :=
  by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

section
variable (hf : (Arr.On (f) (A) (B))) (h : W.Reg A X) (k : W.Reg B Y)
variable (l : (W.η.arr f).map X ≤ Y)
include hf h k l

theorem inc_preMap : (Arr.comp (W.inc B Y) (W.preMap f X Y)) = (Arr.comp (f) (W.inc A X)) := by
  rw [preMap, hf.src, hf.tgt]
  exact hf.incl_subMap (h.map_sat_le k hf l)

theorem postMap_proj : (Arr.comp (W.postMap f X Y) (W.proj A X)) = (Arr.comp (W.proj B Y) (f)) := by
  rw [postMap, hf.src, hf.tgt]
  exact hf.quotMap_proj (h.map_sat_le k hf l)

theorem mono_preMap (m : f.Mono) : (W.preMap f X Y).Mono := by
  rw [preMap, hf.src, hf.tgt]
  exact m.subMap (h.map_sat_le k hf l)

theorem epi_postMap (e : f.Epi) : (W.postMap f X Y).Epi := by
  rw [postMap, hf.src, hf.tgt]
  exact e.quotMap (h.map_sat_le k hf l)

theorem eta_preMap [W.Strict] : W.η.arr (W.preMap f X Y) = (W.η.arr f).subMap X Y := by
  focus (rewrite [preMap, hf.src, hf.tgt, W.η.arr_subMapT (h.map_sat_le k hf l), h.eta_sat, k.eta_sat]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (rw [hf.src]; exact h.sat_le) | (rw [hf.tgt]; exact k.sat_le) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem eta_postMap [W.Strict] : W.η.arr (W.postMap f X Y) = (W.η.arr f).quotMap X Y := by
  focus (rewrite [postMap, hf.src, hf.tgt, W.η.arr_quotMapT (h.map_sat_le k hf l), h.eta_sat, k.eta_sat]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (rw [hf.src]; exact h.sat_le) | (rw [hf.tgt]; exact k.sat_le) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end

theorem preMap_id (A : W.C.Ob) (X) : W.preMap A.id X X = (W.pre A X).id :=
  Arr.subMap_id ..

theorem postMap_id (A : W.C.Ob) (X) : W.postMap A.id X X = (W.post A X).id :=
  Arr.quotMap_id ..

section
variable {D : W.C.Ob} {Z : W.G.Cut}
variable (hf : (Arr.On (f) (A) (B))) (hg : (Arr.On (g) (B) (D)))
variable (h : W.Reg A X) (k : W.Reg B Y) (t : W.Reg D Z)
variable (l : (W.η.arr f).map X ≤ Y) (m : (W.η.arr g).map Y ≤ Z)
include hf hg h k t l m

theorem preMap_comp :
    W.preMap ((Arr.comp (g) (f))) X Z = (Arr.comp (W.preMap g Y Z) (W.preMap f X Y)) := by
  simp only [preMap, Arr.src_comp, Arr.tgt_comp, hf.src, hf.tgt, hg.src, hg.tgt]
  exact Arr.subMap_comp (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.map_sat_le k hf l) (k.map_sat_le t hg m)

theorem postMap_comp :
    W.postMap ((Arr.comp (g) (f))) X Z = (Arr.comp (W.postMap g Y Z) (W.postMap f X Y)) := by
  simp only [postMap, Arr.src_comp, Arr.tgt_comp, hf.src, hf.tgt, hg.src, hg.tgt]
  exact Arr.quotMap_comp (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.map_sat_le k hf l) (k.map_sat_le t hg m)

end

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} {A B D : W.C.Ob} {X Y : W.G.Cut}
  {f g : W.G.Arr} {i p : W.C.Arr}

variable (W) in
theorem integral_cancel_mono (hd : W.Bundle D)
    (hi : (Arr.On (i) (B) (D))) (hm : i.Mono) (hs : W.Saturated D i.im)
    (ht : f.tgt = W.η.ob B) :
    W.Integral A D ((Arr.comp (W.η.arr i) (f))) ↔ W.Integral A B f := by
  have hb := hd.of_mono hi hm
  refine ⟨fun h => ?_, fun h => (W.integral_eta hb hd hi).comp h⟩
  obtain ⟨j, hj, he⟩ := h.lift
  have : j.im ≤ i.im := by
    focus (rewrite [hs.le_iff (hj.tgt ▸ j.im_le_full), W.η.cut_imT, W.η.cut_imT, he]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    exact Arr.im_comp_le_im ..
  obtain ⟨k, hk, hk'⟩ := (Arr.exists_comp_eq_iff hm (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mpr this
  refine W.integral h.left hb (show (Arr.On (k) (A) (B)) by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    ((W.η.mono_arrT hm).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) ?_)
  focus (rewrite [← W.η.arr_compT, hk', he]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

variable (W) in
theorem integral_cancel_epi (ha : W.Bundle A) (hb : W.Bundle B)
    (hp : (Arr.On (p) (A) (B))) (he : p.Epi) (hs : f.src = W.η.ob B) :
    W.Integral A D ((Arr.comp (f) (W.η.arr p))) ↔ W.Integral B D f := by
  refine ⟨fun h => ?_, fun h => h.comp (W.integral_eta ha hb hp)⟩
  obtain ⟨j, hj, hj'⟩ := h.lift
  have : p.ker ≤ j.ker := by
    focus (rewrite [(h.right.saturated_ker hj).le_iff (hp.src ▸ p.ker_le_full), W.η.cut_kerT, W.η.cut_kerT, hj']; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    exact Arr.ker_le_ker_comp ..
  obtain ⟨k, hk, hk'⟩ := (Arr.exists_eq_comp_iff he (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mpr this
  refine W.integral hb h.right (show (Arr.On (k) (B) (D)) by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    ((W.η.epi_arrT he).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) ?_)
  focus (rewrite [← W.η.arr_compT, hk', hj']; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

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
  have := h.le_deg_map (Ob.ker_id (W.η.ob A)) hx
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
    W.Integral B A ((Arr.comp ((W.η.ob A).incl X) (f))) ↔ W.Integral B (W.pre A X) f := by
  rw [← hx.eta_inc]
  exact W.integral_cancel_mono hx.bundle (W.inc_on ..) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hx.saturated_inc
    (ht.trans hx.eta_pre.symm)

theorem integral_comp_proj (hs : f.src = (W.η.ob A).quot X) :
    W.Integral A B ((Arr.comp (f) ((W.η.ob A).proj X))) ↔ W.Integral (W.post A X) B f := by
  rw [← hx.eta_proj]
  exact W.integral_cancel_epi hx.bundle hx.bundle_post (W.proj_on ..)
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (hs.trans hx.eta_post.symm)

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
  W.integral hx.bundle_pre hy.bundle_pre (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.eta_preMap_lift hx hy le)

theorem lift_subMap :
    W.lift (W.pre A X) (W.pre B Y) (f.subMap X Y) = W.preMap (W.lift A B f) X Y :=
  W.lift_eq hx.bundle_pre hy.bundle_pre (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.eta_preMap_lift hx hy le)

theorem quotMap : W.Integral (W.post A X) (W.post B Y) (f.quotMap X Y) :=
  W.integral hx.bundle_post hy.bundle_post (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.eta_postMap_lift hx hy le)

theorem lift_quotMap :
    W.lift (W.post A X) (W.post B Y) (f.quotMap X Y) = W.postMap (W.lift A B f) X Y :=
  W.lift_eq hx.bundle_post hy.bundle_post (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.eta_postMap_lift hx hy le)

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
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.eta_preMap_incl hx)

theorem incl_pre :
    W.incl (W.pre A X) (W.pre B X) = W.preMap (W.incl A B) X X :=
  W.incl_eq hx.bundle_pre (h.reg_iff.mp hx).bundle_pre
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.eta_preMap_incl hx)

theorem eta_postMap_incl :
    W.η.arr (W.postMap (W.incl A B) X X) = (W.η.ob (W.post A X)).id := by
  rw [W.eta_postMap (W.incl_bundle_on ..) hx (h.reg_iff.mp hx), h.eta_incl,
    Arr.quotMap_id, hx.eta_post]
  rw [h.eta_incl, Ob.map_id]
  exact inf_le_left

theorem post : W.Below (W.post A X) (W.post B X) :=
  W.below hx.bundle_post (h.reg_iff.mp hx).bundle_post
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.eta_postMap_incl hx)

theorem incl_post :
    W.incl (W.post A X) (W.post B X) = W.postMap (W.incl A B) X X :=
  W.incl_eq hx.bundle_post (h.reg_iff.mp hx).bundle_post
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (h.eta_postMap_incl hx)

theorem deg_diff_le :
    W.deg B X - W.deg A X ≤ W.d B - W.d A := by
  have := (h.post hx).d_le
  rw [hx.d_post, (h.reg_iff.mp hx).d_post] at this
  rw [sub_le_sub_iff, add_comm]
  exact sub_le_sub_iff.mp this

end Below
end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet

variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}

namespace Neutral

lemma clear_bot (a : W.Neutral A) : W.Clear A ⊥ :=
  ⟨a.bundle.reg_bot, a, a.bundle.deg_bot⟩

lemma clear_full (a : W.Neutral A) : W.Clear A (W.η.ob A).full :=
  ⟨a.bundle.reg_full, a, (W.deg_full A).trans a.eq⟩

lemma le_deg_inf (a : W.Neutral A) (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) :=
  (W.supermod h k).trans (add_le_of_nonpos_right (a.le (h.sup k)))

lemma le_deg_sup (a : W.Neutral A) (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊔ Y) :=
  (W.supermod h k).trans (add_le_of_nonpos_left (a.le (h.inf k)))

lemma le_deg_map (a : W.Neutral A) (h : W.Reg A X) (i : W.Integral A B f) :
    W.deg A X ≤ W.deg B (f.map X) := by
  have H := W.map_supermod (W.lift_on A B f) h i.right.reg_bot
  rw [i.right.deg_bot, add_zero, bot_sup_eq, i.eta_lift] at H
  exact H.trans (add_le_of_nonpos_left (a.le (h.inf (i.reg_comap i.right.reg_bot))))

lemma le_deg_comap (a : W.Neutral A) (b : W.Neutral B) (h : W.Reg B Y)
    (i : W.Integral A B f) :
    W.deg B Y ≤ W.deg A (f.comap Y) := by
  have H := W.map_supermod (W.lift_on A B f) a.bundle.reg_full h
  rw [a.clear_full.eq, zero_add, i.eta_lift, inf_eq_right.mpr (i.reg_comap h).le] at H
  exact H.trans (add_le_of_nonpos_right (b.le (h.sup (i.reg_map a.bundle.reg_full))))

end Neutral

lemma Clear.reg {W : Coh} {A : W.C.Ob} {X : W.G.Cut} (h : W.Clear A X) : W.Reg A X := h.toReg
lemma Reg.clear_of_nonneg {W : Coh} {A : W.C.Ob} {X : W.G.Cut} (hx : W.Reg A X) (h : W.Neutral A) (h' : 0 ≤ W.deg A X) : W.Clear A X := ⟨hx, h, le_antisymm (h.le hx) h'⟩

lemma isClosed_clear (W : Coh) [W.Metric] (A : W.C.Ob) : IsClosed {X | W.Clear A X} := by
  by_cases a : W.Neutral A
  · refine Eq.mp (congrArg IsClosed ?_) ((Metric.closed a.bundle).preimage
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))))
    ext X
    change (W.Reg A X ∧ 0 ≤ W.deg A X) ↔ W.Clear A X
    exact ⟨fun ⟨h, k⟩ => h.clear_of_nonneg a k, fun h => ⟨h.reg, h.eq.ge⟩⟩
  · exact (show {X | W.Clear A X} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr (fun _ h => a (Clear.neutral h))) ▸ isClosed_empty

namespace Clear

lemma inf (h : W.Clear A X) (k : W.Clear A Y) : W.Clear A (X ⊓ Y) :=
  (h.reg.inf k.reg).clear_of_nonneg h.neutral <| by
    simpa only [h.eq, k.eq, zero_add] using h.neutral.le_deg_inf h.reg k.reg

lemma sup (h : W.Clear A X) (k : W.Clear A Y) : W.Clear A (X ⊔ Y) :=
  (h.reg.sup k.reg).clear_of_nonneg h.neutral <| by
    simpa only [h.eq, k.eq, zero_add] using h.neutral.le_deg_sup h.reg k.reg

lemma map (h : W.Clear A X) (i : W.Integral A B f) (b : W.Neutral B) :
    W.Clear B (f.map X) :=
  (i.reg_map h.reg).clear_of_nonneg b (h.eq.ge.trans (h.neutral.le_deg_map h.reg i))

lemma comap (h : W.Clear B Y) (i : W.Integral A B f) (a : W.Neutral A) :
    W.Clear A (f.comap Y) :=
  (i.reg_comap h.reg).clear_of_nonneg a (h.eq.ge.trans (a.le_deg_comap h.neutral h.reg i))

variable [W.Metric] {ι : Sort*} [Nonempty ι] {u : ι → W.G.Cut}

open Conjectures.Bsd.C08Opt in
lemma iInf (h : ∀ i, W.Clear A (u i)) : W.Clear A (⨅ i, u i) :=
  closed_ciInf (W.isClosed_clear A) (fun _ _ => Clear.inf) (OrderBot.bddBelow _) h

open Conjectures.Bsd.C08Opt in
lemma iSup (h : ∀ i, W.Clear A (u i)) : W.Clear A (⨆ i, u i) :=
  closed_ciSup (W.isClosed_clear A) (fun _ _ => Clear.sup)
    ⟨_, Set.forall_mem_range.mpr (fun i => (h i).le)⟩ h

end Clear

lemma Integral.clear_ker (i : W.Integral A B f) (a : W.Neutral A) (b : W.Neutral B) :
    W.Clear A f.ker :=
  b.clear_bot.comap i a

lemma Integral.clear_im (i : W.Integral A B f) (a : W.Neutral A) (b : W.Neutral B) :
    W.Clear B f.im := by
  rw [← Arr.map_full i.on.src]
  exact a.clear_full.map i b

lemma Clear.sat_sup (h : W.Clear A X) (k : W.Clear A Y) :
    W.sat A (X ⊔ Y) = W.sat A X ⊔ W.sat A Y := by
  apply W.sat_eq_of_le (sup_le h.reg.sat_le k.reg.sat_le) (h.reg.eta_sup_sat k.reg)
  have v := W.charge.val (W.sat A X) (W.sat A Y)
  rw [← h.reg.sat_inf k.reg, W.charge_sat, W.charge_sat, W.charge_sat,
      (h.inf k).eq, h.eq, k.eq, zero_add, zero_add] at v
  rw [(h.sup k).eq, v]

lemma Clear.sat_map (h : W.Clear A X) {g : W.C.Arr} (hg : (Arr.On (g) (A) (B))) (b : W.Neutral B) :
    W.sat B ((W.η.arr g).map X) = g.map (W.sat A X) := by
  apply W.sat_eq_of_le (by rw [← hg.tgt]; exact Arr.map_le_full _ _) (h.reg.eta_map_sat hg.src)
  have i := W.integral_eta h.bundle b.bundle hg
  have k := i.clear_ker h.neutral b
  rw [(h.map i b).eq, W.charge.map_eq_gap (hg.src.symm ▸ h.reg.sat_le),
      Charge.gap, ← b.bundle.sat_ker hg, ← h.reg.sat_inf k.reg,
      W.charge_sat, W.charge_sat, h.eq, (h.inf k).eq, sub_self]

lemma Neutral.saturated_im (a : W.Neutral A) (b : W.Neutral B)
    {g : W.C.Arr} (hg : (Arr.On (g) (A) (B))) : W.Saturated B g.im := by
  have i := W.integral_eta a.bundle b.bundle hg
  have h := (a.clear_full.map i b).reg.saturated
  rwa [a.clear_full.sat_map hg b, W.sat_full, Arr.map_full hg.src] at h

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Ob
open Arr Cut

variable {C : Sheet} [C.Tensor]
  {X Y Z : C.Ob} {f g : C.Arr}
  {U V W : C.Cut}

section
variable (X Y Z : C.Ob)

@[simp] theorem src_plusMul : (plusMul X Y Z).src = ((HasPlus.plus (X) (Y))) * Z := by simp [plusMul]
@[simp] theorem tgt_plusMul : (plusMul X Y Z).tgt = (HasPlus.plus (X * Z) (Y * Z)) := by simp [plusMul]

theorem plusMul_on : (Arr.On (plusMul X Y Z) (((HasPlus.plus (X) (Y))) * Z) ((HasPlus.plus (X * Z) (Y * Z)))) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem fst_plusMul :
    (Arr.comp ((X * Z).fst (Y * Z)) (plusMul X Y Z)) = X.fst Y * Z.id := by
  rw [plusMul]; simpa only [Arr.tgt_mul, Ob.tgt_fst, Ob.tgt_id, Ob.tgt_snd] using Arr.fst_comp_pair (X.fst Y * Z.id) (X.snd Y * Z.id)

@[simp] theorem snd_plusMul :
    (Arr.comp ((X * Z).snd (Y * Z)) (plusMul X Y Z)) = X.snd Y * Z.id := by
  rw [plusMul]; simpa only [Arr.tgt_mul, Ob.tgt_fst, Ob.tgt_id, Ob.tgt_snd] using Arr.snd_comp_pair (f := X.fst Y * Z.id) (g := X.snd Y * Z.id) rfl rfl (by simp)

@[simp] theorem plusMul_inl :
    (Arr.comp (plusMul X Y Z) (X.inl Y * Z.id)) = (X * Z).inl (Y * Z) := by
  focus (rewrite [plusMul, pair_comp, ← comp_mul_id, ← comp_mul_id,
       fst_inl, snd_inl, zero_mul_arr, ← id_mul, pair_zero_right]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact Arr.comp_id (by simp)

@[simp] theorem plusMul_inr :
    (Arr.comp (plusMul X Y Z) (X.inr Y * Z.id)) = (X * Z).inr (Y * Z) := by
  focus (rewrite [plusMul, pair_comp, ← comp_mul_id, ← comp_mul_id,
       fst_inr, snd_inr, zero_mul_arr, ← id_mul, pair_zero_left]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact Arr.comp_id (by simp)

end

section
variable (Z X Y : C.Ob)

@[simp] theorem src_mulPlus : (mulPlus Z X Y).src = Z * ((HasPlus.plus (X) (Y))) := by simp [mulPlus]
@[simp] theorem tgt_mulPlus : (mulPlus Z X Y).tgt = (HasPlus.plus (Z * X) (Z * Y)) := by simp [mulPlus]

theorem mulPlus_on : (Arr.On (mulPlus Z X Y) (Z * ((HasPlus.plus (X) (Y)))) ((HasPlus.plus (Z * X) (Z * Y)))) := by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))

@[simp] theorem fst_mulPlus :
    (Arr.comp ((Z * X).fst (Z * Y)) (mulPlus Z X Y)) = Z.id * X.fst Y := by
  rw [mulPlus]; simpa only [Arr.tgt_mul, Ob.tgt_fst, Ob.tgt_id, Ob.tgt_snd] using Arr.fst_comp_pair (Z.id * X.fst Y) (Z.id * X.snd Y)

@[simp] theorem snd_mulPlus :
    (Arr.comp ((Z * X).snd (Z * Y)) (mulPlus Z X Y)) = Z.id * X.snd Y := by
  rw [mulPlus]; simpa only [Arr.tgt_mul, Ob.tgt_fst, Ob.tgt_id, Ob.tgt_snd] using Arr.snd_comp_pair (f := Z.id * X.fst Y) (g := Z.id * X.snd Y) rfl rfl (by simp)

@[simp] theorem mulPlus_inl :
    (Arr.comp (mulPlus Z X Y) (Z.id * X.inl Y)) = (Z * X).inl (Z * Y) := by
  focus (rewrite [mulPlus, pair_comp, ← id_mul_comp, ← id_mul_comp,
       fst_inl, snd_inl, mul_zero_arr, ← id_mul, pair_zero_right]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact Arr.comp_id (by simp)

@[simp] theorem mulPlus_inr :
    (Arr.comp (mulPlus Z X Y) (Z.id * X.inr Y)) = (Z * X).inr (Z * Y) := by
  focus (rewrite [mulPlus, pair_comp, ← id_mul_comp, ← id_mul_comp,
       fst_inr, snd_inr, mul_zero_arr, ← id_mul, pair_zero_left]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact Arr.comp_id (by simp)

end

section
variable (X Y Z : C.Ob)

theorem plusMul_copair :
    (Arr.comp (plusMul X Y Z) ((X.inl Y * Z.id).copair (X.inr Y * Z.id))) =
      ((HasPlus.plus (X * Z) (Y * Z))).id := by
  focus (rewrite [comp_copair, plusMul_inl, plusMul_inr, copair_inl_inr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem copair_plusMul :
    (Arr.comp ((X.inl Y * Z.id).copair (X.inr Y * Z.id)) (plusMul X Y Z)) =
      (((HasPlus.plus (X) (Y))) * Z).id := by
  focus (rewrite [plusMul, copair_pair, ← comp_mul_id, ← comp_mul_id,
       ← add_mul_arr, inl_fst_add_inr_snd, ← id_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem mono_plusMul : (plusMul X Y Z).Mono :=
  mono_of_left_inv ((copair_plusMul ..).trans (by rw [src_plusMul]))

@[simp] theorem epi_plusMul : (plusMul X Y Z).Epi :=
  epi_of_right_inv ((plusMul_copair ..).trans (by rw [tgt_plusMul]))

@[simp] theorem iso_plusMul : (plusMul X Y Z).Iso :=
  ⟨mono_plusMul .., epi_plusMul ..⟩

theorem inv_plusMul :
    (plusMul X Y Z).inv = (X.inl Y * Z.id).copair (X.inr Y * Z.id) :=
  (iso_plusMul ..).inv_eq_of_right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by rw [plusMul_copair, tgt_plusMul])

end

section
variable (Z X Y : C.Ob)

theorem mulPlus_copair :
    (Arr.comp (mulPlus Z X Y) ((Z.id * X.inl Y).copair (Z.id * X.inr Y))) =
      ((HasPlus.plus (Z * X) (Z * Y))).id := by
  focus (rewrite [comp_copair, mulPlus_inl, mulPlus_inr, copair_inl_inr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem copair_mulPlus :
    (Arr.comp ((Z.id * X.inl Y).copair (Z.id * X.inr Y)) (mulPlus Z X Y)) =
      (Z * ((HasPlus.plus (X) (Y)))).id := by
  focus (rewrite [mulPlus, copair_pair, ← id_mul_comp, ← id_mul_comp,
       ← mul_add_arr, inl_fst_add_inr_snd, ← id_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem mono_mulPlus : (mulPlus Z X Y).Mono :=
  mono_of_left_inv ((copair_mulPlus ..).trans (by rw [src_mulPlus]))

@[simp] theorem epi_mulPlus : (mulPlus Z X Y).Epi :=
  epi_of_right_inv ((mulPlus_copair ..).trans (by rw [tgt_mulPlus]))

@[simp] theorem iso_mulPlus : (mulPlus Z X Y).Iso :=
  ⟨mono_mulPlus .., epi_mulPlus ..⟩

theorem inv_mulPlus :
    (mulPlus Z X Y).inv = (Z.id * X.inl Y).copair (Z.id * X.inr Y) :=
  (iso_mulPlus ..).inv_eq_of_right (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by rw [mulPlus_copair, tgt_mulPlus])

end

theorem plusMul_pair (nf : f.tgt = X) (ng : g.tgt = Y) {h : C.Arr}
    (nh : h.tgt = Z) (s : f.src = g.src) :
    (Arr.comp (plusMul X Y Z) ((f.pair g) * h)) = (f * h).pair (g * h) := by
  rw [plusMul, pair_comp, ← comp_mul_comp, ← comp_mul_comp,
      show Arr.comp (X.fst Y) (f.pair g) = f by simpa only [nf, ng] using Arr.fst_comp_pair f g,
      show Arr.comp (X.snd Y) (f.pair g) = g by simpa only [nf, ng] using Arr.snd_comp_pair nf ng s,
      id_comp nh] <;> simp [nf, ng, nh, s]

theorem copair_mul (nf : f.src = X) (ng : g.src = Y) {h : C.Arr}
    (nh : h.src = Z) (t : f.tgt = g.tgt) :
    (f.copair g) * h = (Arr.comp ((f * h).copair (g * h)) (plusMul X Y Z)) := by
  focus (rewrite [plusMul, copair_pair, ← comp_mul_comp, ← comp_mul_comp, comp_id,
       ← add_mul_arr, ← nf, ← ng]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem plusMul_nat (f g h : C.Arr) :
    (Arr.comp (plusMul f.tgt g.tgt h.tgt) (((HasPlus.plus (f) (g))) * h)) =
      (Arr.comp (((HasPlus.plus (f * h) (g * h)))) (plusMul f.src g.src h.src)) := by
  focus (rewrite [plus_eq_pair f g, plusMul_pair, plusMul, plus_pair, ← comp_mul_comp,
       ← comp_mul_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mulPlus_pair (nf : f.tgt = X) (ng : g.tgt = Y) {h : C.Arr}
    (nh : h.tgt = Z) (s : f.src = g.src) :
    (Arr.comp (mulPlus Z X Y) (h * (f.pair g))) = (h * f).pair (h * g) := by
  rw [mulPlus, pair_comp, ← comp_mul_comp, ← comp_mul_comp,
      show Arr.comp (X.fst Y) (f.pair g) = f by simpa only [nf, ng] using Arr.fst_comp_pair f g,
      show Arr.comp (X.snd Y) (f.pair g) = g by simpa only [nf, ng] using Arr.snd_comp_pair nf ng s,
      id_comp nh] <;> simp [nf, ng, nh, s]

theorem mul_copair (nf : f.src = X) (ng : g.src = Y) {h : C.Arr}
    (nh : h.src = Z) (t : f.tgt = g.tgt) :
    h * (f.copair g) = (Arr.comp ((h * f).copair (h * g)) (mulPlus Z X Y)) := by
  focus (rewrite [mulPlus, copair_pair, ← comp_mul_comp, ← comp_mul_comp, comp_id,
       ← mul_add_arr, ← nf, ← ng]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mulPlus_nat (h f g : C.Arr) :
    (Arr.comp (mulPlus h.tgt f.tgt g.tgt) (h * ((HasPlus.plus (f) (g))))) =
      (Arr.comp (((HasPlus.plus (h * f) (h * g)))) (mulPlus h.src f.src g.src)) := by
  focus (rewrite [plus_eq_pair f g, mulPlus_pair, mulPlus, plus_pair, ← comp_mul_comp,
       ← comp_mul_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem plusMul_nat_on {X' Y' Z' : C.Ob} {h : C.Arr}
    (nf : (Arr.On (f) (X) (X'))) (ng : (Arr.On (g) (Y) (Y'))) (nh : (Arr.On (h) (Z) (Z'))) :
    (Arr.comp (plusMul X' Y' Z') (((HasPlus.plus (f) (g))) * h)) =
      (Arr.comp (((HasPlus.plus (f * h) (g * h)))) (plusMul X Y Z)) := by
  rw [← nf.tgt, ← ng.tgt, ← nh.tgt, plusMul_nat, nf.src, ng.src, nh.src]

theorem tgt_plusMul_ext (nf : f.tgt = ((HasPlus.plus (X) (Y))) * Z) (ng : g.tgt = ((HasPlus.plus (X) (Y))) * Z)
    (hl : (Arr.comp (X.fst Y * Z.id) (f)) = (Arr.comp (X.fst Y * Z.id) (g)))
    (hr : (Arr.comp (X.snd Y * Z.id) (f)) = (Arr.comp (X.snd Y * Z.id) (g))) : f = g := by
  apply (mono_plusMul X Y Z).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [plusMul, pair_comp, pair_comp, hl, hr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem src_plusMul_ext (nf : f.src = ((HasPlus.plus (X) (Y))) * Z) (ng : g.src = ((HasPlus.plus (X) (Y))) * Z)
    (hl : (Arr.comp (f) (X.inl Y * Z.id)) = (Arr.comp (g) (X.inl Y * Z.id)))
    (hr : (Arr.comp (f) (X.inr Y * Z.id)) = (Arr.comp (g) (X.inr Y * Z.id))) : f = g := by
  apply (iso_plusMul X Y Z).inv.epi.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [inv_plusMul, comp_copair, comp_copair, hl, hr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mulPlus_nat_on {X' Y' Z' : C.Ob} {h : C.Arr}
    (nf : (Arr.On (f) (X) (X'))) (ng : (Arr.On (g) (Y) (Y'))) (nh : (Arr.On (h) (Z) (Z'))) :
    (Arr.comp (mulPlus Z' X' Y') (h * ((HasPlus.plus (f) (g))))) =
      (Arr.comp (((HasPlus.plus (h * f) (h * g)))) (mulPlus Z X Y)) := by
  rw [← nf.tgt, ← ng.tgt, ← nh.tgt, mulPlus_nat, nf.src, ng.src, nh.src]

theorem tgt_mulPlus_ext (nf : f.tgt = Z * ((HasPlus.plus (X) (Y)))) (ng : g.tgt = Z * ((HasPlus.plus (X) (Y))))
    (hl : (Arr.comp (Z.id * X.fst Y) (f)) = (Arr.comp (Z.id * X.fst Y) (g)))
    (hr : (Arr.comp (Z.id * X.snd Y) (f)) = (Arr.comp (Z.id * X.snd Y) (g))) : f = g := by
  apply (mono_mulPlus Z X Y).cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [mulPlus, pair_comp, pair_comp, hl, hr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem src_mulPlus_ext (nf : f.src = Z * ((HasPlus.plus (X) (Y)))) (ng : g.src = Z * ((HasPlus.plus (X) (Y))))
    (hl : (Arr.comp (f) (Z.id * X.inl Y)) = (Arr.comp (g) (Z.id * X.inl Y)))
    (hr : (Arr.comp (f) (Z.id * X.inr Y)) = (Arr.comp (g) (Z.id * X.inr Y))) : f = g := by
  apply (iso_mulPlus Z X Y).inv.epi.cancel (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  focus (rewrite [inv_mulPlus, comp_copair, comp_copair, hl, hr]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem im_copair_mul (t : f.tgt = g.tgt) (h : C.Arr) :
    ((f.copair g) * h).im = (f * h).im ⊔ (g * h).im := by
  focus (rewrite [copair_mul rfl rfl rfl t, (epi_plusMul ..).im_comp, im_copair]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ker_pair_mul (s : f.src = g.src) (h : C.Arr) :
    ((f.pair g) * h).ker = (f * h).ker ⊓ (g * h).ker := by
  focus (rewrite [← (mono_plusMul f.tgt g.tgt h.tgt).ker_comp,
       plusMul_pair, ker_pair]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem map_plusMul_box [C.Rectangle] (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ Z.full) :
    (plusMul X Y Z).map ((X.box Y U V) * W) =
      (X * Z).box (Y * Z) (U * W) (V * W) := by
  rw [box, sup_mul_cut, map_sup,
      ← map_mul_id hu hw,
      ← map_mul_id hv hw,
      ← map_comp, ← map_comp, plusMul_inl, plusMul_inr]
  rfl

theorem im_mul_copair (t : f.tgt = g.tgt) (h : C.Arr) :
    (h * (f.copair g)).im = (h * f).im ⊔ (h * g).im := by
  focus (rewrite [mul_copair rfl rfl rfl t, (epi_mulPlus ..).im_comp, im_copair]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem ker_mul_pair (s : f.src = g.src) (h : C.Arr) :
    (h * (f.pair g)).ker = (h * f).ker ⊓ (h * g).ker := by
  focus (rewrite [← (mono_mulPlus h.tgt f.tgt g.tgt).ker_comp,
       mulPlus_pair, ker_pair]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem map_mulPlus_box [C.Rectangle] (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ Z.full) :
    (mulPlus Z X Y).map (W * (X.box Y U V)) =
      (Z * X).box (Z * Y) (W * U) (W * V) := by
  rw [box, mul_sup_cut, map_sup,
      ← map_id_mul hw hu,
      ← map_id_mul hw hv,
      ← map_comp, ← map_comp, mulPlus_inl, mulPlus_inr]
  rfl

theorem mulPlus_swap (X Y Z : C.Ob) :
    (Arr.comp (mulPlus Z X Y) (((HasPlus.plus (X) (Y))).swap Z)) =
      (Arr.comp (((HasPlus.plus (X.swap Z) (Y.swap Z)))) (plusMul X Y Z)) := by
  focus (rewrite [mulPlus, pair_comp, plusMul, plus_pair,
       swap_nat_of_tgt, swap_nat_of_tgt, src_fst, src_id, src_snd]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem plusMul_swap (Z X Y : C.Ob) :
    (Arr.comp (plusMul X Y Z) (Z.swap ((HasPlus.plus (X) (Y))))) =
      (Arr.comp (((HasPlus.plus (Z.swap X) (Z.swap Y)))) (mulPlus Z X Y)) := by
  focus (rewrite [plusMul, pair_comp, mulPlus, plus_pair,
       swap_nat_of_tgt, swap_nat_of_tgt, src_id, src_fst, src_snd]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

@[simp] theorem plusMul_one (X Y : C.Ob) :
    plusMul X Y 1 = ((HasPlus.plus (X) (Y))).id := by simp [plusMul,id_one]

@[simp] theorem one_mulPlus (X Y : C.Ob) :
    mulPlus 1 X Y = ((HasPlus.plus (X) (Y))).id := by simp [mulPlus,id_one]

theorem plusMul_mul (X Y Z T : C.Ob) :
    plusMul X Y (Z*T) =
      (Arr.comp (plusMul (X*Z) (Y*Z) T) (plusMul X Y Z * T.id)) := by
  focus (rewrite [plusMul.eq_def X Y Z, plusMul_pair, plusMul, id_mul,
       mul_assoc, mul_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_mulPlus (T Z X Y : C.Ob) :
    mulPlus (T*Z) X Y =
      (Arr.comp (mulPlus T (Z*X) (Z*Y)) (T.id * mulPlus Z X Y)) := by
  focus (rewrite [mulPlus.eq_def Z X Y, mulPlus_pair, mulPlus, id_mul,
       mul_assoc, mul_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem plusMul_mulPlus (T X Y Z : C.Ob) :
    (Arr.comp (plusMul (T*X) (T*Y) Z) (mulPlus T X Y * Z.id)) =
      (Arr.comp (mulPlus T (X*Z) (Y*Z)) (T.id * plusMul X Y Z)) := by
  focus (rewrite [mulPlus.eq_def T X Y, plusMul_pair, plusMul, mulPlus_pair,
       mul_assoc, mul_assoc]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Conjectures.Bsd.SeedC03.Sheet.Ob

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Arr Ob Cut

variable {C : Sheet}
  {f g f' g' u v w : C.Arr} {X Y Z : C.Ob}

 
theorem Exact.of_epi_epi_mono (p : Exact f g)
    (eu : u.Epi) (ev : v.Epi) (mw : w.Mono)
    (sf : (Arr.comp (v) (f)) = (Arr.comp (f') (u))) (sg : (Arr.comp (w) (g)) = (Arr.comp (g') (v)))
    (hu : u.tgt = f'.src)
    (hv : v.tgt = g'.src)
    (hw : g.tgt = w.src) :
    Exact f' g' := by
  refine ⟨?_, ?_⟩
  · simpa only [tgt_comp,hv] using congrArg Arr.tgt sf.symm
  rw [← eu.im_comp hu, ← sf, im_comp, p.eq, ← mw.ker_comp hw, sg,
      ker_comp hv, ev.map_comap (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))]

variable [C.Tensor]

namespace Arr

theorem Epi.mul_flip (e : (f*g).Epi) : (g*f).Epi := by
  rw [← swap_conj]
  exact (epi_swap ..).comp (e.comp (epi_swap ..) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem Mono.mul_flip (m : (f*g).Mono) : (g*f).Mono := by
  rw [← swap_conj]
  exact (mono_swap ..).comp (m.comp (mono_swap ..) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

end Arr

theorem Exact.mul_flip (p : Exact (f*f') (g*g'))
    (e : f.tgt = g.src) (e' : f'.tgt = g'.src) :
    Exact (f'*f) (g'*g) :=
  p.of_epi_epi_mono (epi_swap ..) (epi_swap ..) (mono_swap ..)
    (swap_nat ..) (swap_nat_of_src e.symm e'.symm)
    (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

namespace Ob.Flat

theorem exact_mul_id (h : X.Flat) (p : Exact f g) :
    Exact (f * X.id) (g * X.id) :=
  h p

theorem exact_id_mul (h : X.Flat) (p : Exact f g) :
    Exact (X.id * f) (X.id * g) :=
  (h p).mul_flip p.mid rfl

theorem mono_mul_id (h : X.Flat) (m : f.Mono) : (f * X.id).Mono := by
  have p : Exact ((0 : C.Ob).zero f.src) f := ⟨rfl,by rw [im_zero,m.ker]⟩
  rw [Mono, ← (h p).eq, zero_mul_arr, im_zero]

theorem epi_mul_id (h : X.Flat) (e : f.Epi) : (f * X.id).Epi := by
  have p : Exact f (f.tgt.zero 0) := ⟨rfl,by rw [ker_zero,e.im]⟩
  rw [Epi, (h p).eq, zero_mul_arr, ker_zero, src_id, tgt_mul, tgt_id]

theorem mono_id_mul (h : X.Flat) (m : f.Mono) : (X.id * f).Mono :=
  (h.mono_mul_id m).mul_flip

theorem epi_id_mul (h : X.Flat) (e : f.Epi) : (X.id * f).Epi :=
  (h.epi_mul_id e).mul_flip

theorem shortExact_mul_id (h : X.Flat) (p : ShortExact f g) :
    ShortExact (f * X.id) (g * X.id) :=
  ⟨h p.toExact, h.mono_mul_id p.mono, h.epi_mul_id p.epi⟩

theorem shortExact_id_mul (h : X.Flat) (p : ShortExact f g) :
    ShortExact (X.id * f) (X.id * g) :=
  ⟨h.exact_id_mul p.toExact, h.mono_id_mul p.mono, h.epi_id_mul p.epi⟩

end Ob.Flat

section
variable [C.Biexact]

theorem Ob.flat (X : C.Ob) : X.Flat := Biexact.flat X

instance : C.RightExact where
  epi X _ e := X.flat.epi_mul_id e
  exact X _ _ p _ := X.flat p

theorem Exact.mul_id (p : Exact f g) (X : C.Ob) :
    Exact (f * X.id) (g * X.id) :=
  X.flat p

theorem Exact.id_mul (p : Exact f g) (X : C.Ob) :
    Exact (X.id * f) (X.id * g) :=
  X.flat.exact_id_mul p

theorem ShortExact.mul_id (p : ShortExact f g) (X : C.Ob) :
    ShortExact (f * X.id) (g * X.id) :=
  X.flat.shortExact_mul_id p

theorem ShortExact.id_mul (p : ShortExact f g) (X : C.Ob) :
    ShortExact (X.id * f) (X.id * g) :=
  X.flat.shortExact_id_mul p

theorem Arr.Mono.mul (mf : f.Mono) (mg : g.Mono) : (f*g).Mono := by
  rw [mul_eq_comp]
  exact (g.tgt.flat.mono_mul_id mf).comp (f.src.flat.mono_id_mul mg) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

end

section
variable [C.RightExact]

theorem Arr.Epi.mul_id (e : f.Epi) (X : C.Ob) : (f * X.id).Epi :=
  RightExact.epi X e

theorem Arr.Epi.id_mul (e : f.Epi) (X : C.Ob) : (X.id * f).Epi :=
  (e.mul_id X).mul_flip

theorem Arr.Epi.mul (ef : f.Epi) (eg : g.Epi) : (f*g).Epi := by
  rw [mul_eq_comp]
  exact (ef.mul_id _).comp (eg.id_mul _) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem Exact.mul_id_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (f * X.id) (g * X.id) :=
  RightExact.exact X p e

theorem Exact.id_mul_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (X.id * f) (X.id * g) :=
  (p.mul_id_of_epi e X).mul_flip p.mid rfl

end

namespace Ob

@[simp] theorem flat_one : (1 : C.Ob).Flat := by
  intro f g p
  rw [id_one, mul_one, mul_one]
  exact p

theorem Flat.mul (h : X.Flat) (k : Y.Flat) : (X*Y).Flat := by
  intro f g p
  rw [id_mul, ← mul_assoc, ← mul_assoc]
  exact k (h p)

end Ob

theorem Exact.im_le_ker_mul_id (p : Exact f g) (X : C.Ob) :
    (f * X.id).im ≤ (g * X.id).ker := by
  have m : (f * X.id).tgt = (g * X.id).src := by simp [p.mid]
  rw [← comp_eq_zero_iff m, ← comp_mul_id p.mid, (Arr.comp_eq_zero_iff p.mid).mpr p.eq.le, zero_mul_arr]
  simp

theorem Arr.cylinder_comm (f u : C.Arr) :
    (Arr.comp (f * u.tgt.id) (f.src.id * u)) = (Arr.comp (f.tgt.id * u) (f * u.src.id)) :=
  (mul_eq_comp ..).symm.trans (mul_eq_comp' ..)

theorem Arr.cylinder_comm_on (hf : (Arr.On (f) (X) (Y))) {W : C.Ob} (hu : (Arr.On (u) (Z) (W))) :
    (Arr.comp (f * W.id) (X.id * u)) = (Arr.comp (Y.id * u) (f * Z.id)) := by
  rw [← hu.tgt, ← hu.src, ← hf.src, ← hf.tgt, cylinder_comm]

theorem Arr.map_cylinder_ker_le (f u : C.Arr) :
    (f.src.id * u).map (f * u.src.id).ker ≤ (f * u.tgt.id).ker := by
  rw [map_le_iff_le_comap (by simpa [Arr.src_mul, Ob.src_id] using (f * u.src.id).ker_le_full), ← ker_comp (by simp), cylinder_comm]
  exact ker_le_ker_comp ..

theorem Arr.map_cylinder_im_le (f u : C.Arr) :
    (f.tgt.id * u).map (f * u.src.id).im ≤ (f * u.tgt.id).im := by
  rw [← im_comp, ← cylinder_comm]
  exact im_comp_le_im ..

namespace Ob

theorem Flat.retract (h : Y.Flat)
    (hu : (Arr.On (u) (X) (Y))) (hv : (Arr.On (v) (Y) (X))) (e : (Arr.comp (v) (u)) = X.id) :
    X.Flat := by
  intro f g p
  refine ⟨by simp [p.mid], le_antisymm (p.im_le_ker_mul_id X) ?_⟩
  have hk := map_cylinder_ker_le g u
  rw [hu.src, hu.tgt, ← (h p).eq] at hk
  have hi := map_cylinder_im_le f v
  rw [hv.src, hv.tgt, p.mid] at hi
  refine le_trans ?_ (((g.src.id * v).map_mono hk).trans hi)
  focus (rewrite [← map_comp, ← id_mul_comp, e, ← id_mul, map_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  exact le_inf le_rfl (by rw [show g.src * X = (g * X.id).src by simp]; exact (g * X.id).ker_le_full)

theorem Flat.iso (h : X.Flat) (hf : (Arr.On (f) (X) (Y))) (i : f.Iso) : Y.Flat :=
  h.retract (u := f.inv) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) hf (by rw [i.comp_inv, hf.tgt])

theorem flat_iff_of_iso (hf : (Arr.On (f) (X) (Y))) (i : f.Iso) : X.Flat ↔ Y.Flat :=
  ⟨fun h => h.iso hf i, fun k => k.iso (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) i.inv⟩

theorem Flat.mul_flip (h : (X*Y).Flat) : (Y*X).Flat :=
  h.iso (swap_on ..) (iso_swap ..)

theorem flat_of_full_bot (h : X.full = ⊥) : X.Flat := by
  refine flat_one.retract (u := X.zero 1) (v := (1 : C.Ob).zero X) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) ?_
  rw [zero_comp, src_zero]
  exact ((eq_zero_iff_im (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))).mpr (by rw [im_id,h])).symm

@[simp] theorem flat_zero : (0 : C.Ob).Flat := flat_of_full_bot full_zero

@[simp] theorem flat_tag [C.Tag] (X : C.Ob) (r : ℝ) :
    (X.tag r).Flat ↔ X.Flat :=
  (flat_iff_of_iso (enter_on ..) (iso_enter ..)).symm

end Ob

omit [C.Tensor] in
 
theorem Exact.of_epi_mono_mono (p : Exact f' g')
    (eu : u.Epi) (mv : v.Mono) (mw : w.Mono)
    (sf : (Arr.comp (v) (f)) = (Arr.comp (f') (u))) (sg : (Arr.comp (w) (g)) = (Arr.comp (g') (v)))
    (hu : u.tgt = f'.src)
    (hv : f.tgt = v.src)
    (hw : g.tgt = w.src) :
    Exact f g := by
  have mid : v.tgt = g'.src := by
    simpa only [tgt_comp,p.mid] using congrArg Arr.tgt sf
  refine ⟨?_, ?_⟩
  · simpa only [src_comp, ← hv] using congrArg Arr.src sg.symm
  rw [← mw.ker_comp hw, sg, ker_comp mid, ← p.eq, ← eu.im_comp hu, ← sf,
      im_comp, mv.comap_map (by rw [← hv]; exact Arr.im_le_full _)]

theorem Ob.mulPlus_nat_id (f : C.Arr) (X Y : C.Ob) :
    (Arr.comp (mulPlus f.tgt X Y) (f * ((HasPlus.plus (X) (Y))).id)) =
      (Arr.comp (((HasPlus.plus (f * X.id) (f * Y.id)))) (mulPlus f.src X Y)) := by
  simpa only [src_id,tgt_id,id_plus_id] using mulPlus_nat f X.id Y.id

theorem Ob.plusMul_nat_id (X Y : C.Ob) (f : C.Arr) :
    (Arr.comp (plusMul X Y f.tgt) (((HasPlus.plus (X) (Y))).id * f)) =
      (Arr.comp (((HasPlus.plus (X.id * f) (Y.id * f)))) (plusMul X Y f.src)) := by
  simpa only [src_id,tgt_id,id_plus_id] using plusMul_nat X.id Y.id f

theorem Ob.Flat.plus (h : X.Flat) (k : Y.Flat) : ((HasPlus.plus (X) (Y))).Flat := by
  intro f g p
  apply ((h p).plus (k p)).of_epi_mono_mono
    (epi_mulPlus ..) (mono_mulPlus ..) (mono_mulPlus g.tgt X Y)
    (mulPlus_nat_id ..) _ (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
  rw [p.mid, mulPlus_nat_id]

@[simp] theorem Ob.flat_plus :
    ((HasPlus.plus (X) (Y))).Flat ↔ X.Flat ∧ Y.Flat := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.plus h.2⟩
  · exact h.retract (u := X.inl Y) (v := X.fst Y) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ Ob.fst_inl
  · exact h.retract (u := X.inr Y) (v := X.snd Y) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ Ob.snd_inr

 
class EnoughFlat (C : Sheet) [C.Tensor] : Prop where
  cover (X : C.Ob) : ∃ p : C.Arr, p.tgt = X ∧ p.Epi ∧ p.src.Flat

instance [C.Biexact] : C.EnoughFlat where
  cover X := ⟨X.id, rfl, epi_id _, X.flat⟩

omit [C.Tensor] in
theorem Arr.Mono.exists_epi_over (m : g.Mono) (t : f.tgt = g.tgt) (e : f.im = g.im) :
    ∃ u : C.Arr, u.tgt = g.src ∧ u.Epi ∧ (Arr.comp (g) (u)) = f := by
  obtain ⟨u,h,rfl⟩ := (exists_comp_eq_iff m t).mpr e.le
  refine ⟨u,h.tgt,?_,rfl⟩
  rw [Epi,h.tgt]
  apply (m.map_inj (by rw [← h.tgt]; exact u.im_le_full) le_rfl).mp
  rw [map_full rfl, ← im_comp, e]

omit [C.Tensor] in
theorem Arr.exists_epi_mono_fact [C.Reg] (f : C.Arr) :
    ∃ u v : C.Arr, u.tgt = v.src ∧ u.Epi ∧ v.Mono ∧ (Arr.comp (v) (u)) = f := by
  obtain ⟨u,tu,e,c⟩ := (mono_incl f.tgt f.im).exists_epi_over (f := f) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))
    (im_incl f.im_le_full).symm
  exact ⟨u, _, tu, e, mono_incl .., c⟩

theorem Ob.flat_iff_mono [C.Reg] [C.RightExact] :
    X.Flat ↔ ∀ f : C.Arr, f.Mono → (f * X.id).Mono := by
  refine ⟨fun h _ => h.mono_mul_id, ?_⟩
  intro h f g p
  obtain ⟨u,v,t,e,m,rfl⟩ := g.exists_epi_mono_fact
  have q : Exact f u := ⟨p.mid, p.eq.trans (m.ker_comp t)⟩
  rw [comp_mul_id t]
  have qx := q.mul_id_of_epi e X
  exact ⟨by simp [qx.mid, t], by rw [qx.eq, (h v m).ker_comp (by simp [t])]⟩

 
theorem rightExact_of_kernels
    (epi : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, (g * X.id).Epi)
    (test : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, ∃ f : C.Arr, Exact f g ∧ f.Mono ∧
      Exact (f * X.id) (g * X.id)) :
    C.RightExact where
  epi X g e := epi g e X
  exact X f g p e := by
    obtain ⟨v,q,m,h⟩ := test g e X
    obtain ⟨u,t,d,rfl⟩ :=
      m.exists_epi_over (p.mid.trans q.mid.symm) (p.eq.trans q.eq.symm)
    rw [comp_mul_id t]
    exact ⟨by simp [h.mid, t], by rw [Arr.im_comp, (epi _ d _).im, show (u * X.id).tgt = (v * X.id).src by simp [t], Arr.map_full rfl, h.eq]⟩

 
theorem Cut.wt_mul_rotation [C.Rectangle] {U V : C.Cut}
    (h : U*V ≤ (X*Y*Z).full) :
    U*V ≤ (X*(Y*Z)).full := by rwa [← mul_assoc]

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Sheet.Ob Sheet.Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut}

@[simp] theorem r_one : W.r 1 = 1 := by
  simpa only [W.η.splits.unit_on.src,W.η.splits.unit_on.tgt,rk_eta,rk_one]
    using W.η.splits.unit_iso.rk_eq

@[simp] theorem r_mul (A B) : W.r (A * B) = W.r A * W.r B := by
  have t := W.η.splits.split_on A B
  simpa only [t.src,t.tgt,rk_mul,rk_eta] using
    (W.η.splits.split_iso A B (W.η.dom_all A) (W.η.dom_all B)).rk_eq

@[simp] theorem tor_mul : W.Tor (A * B) ↔ W.Tor A ∨ W.Tor B := by
  rw [Tor,r_mul,mul_eq_zero]
  rfl

theorem Tor.mul_right {W : Coh} {A} (a : W.Tor A) (B) : W.Tor (A * B) :=
  W.tor_mul.mpr (Or.inl a)

theorem Tor.mul_left {W : Coh} {B} (b : W.Tor B) (A) : W.Tor (A * B) :=
  W.tor_mul.mpr (Or.inr b)

@[simp] theorem d_one : W.d 1 = 0 := by
  have h := W.d_mul W.bundle_one 1
  rw [r_one,one_mul,one_mul,mul_one] at h
  exact (add_eq_left.mp h.symm)

theorem d_mul_comm (A B) : W.d (A * B) = W.d (B * A) :=
  W.d_iso (swap_on ..) (iso_swap ..)

theorem d_mul' (A) (b : W.Bundle B) :
    W.d (A * B) = W.r A * W.d B + W.d A * W.r B := by
  rw [d_mul_comm, W.d_mul b,add_comm,mul_comm (W.r B),mul_comm (W.d B)]

theorem charge_mul_full (hu : U ≤ A.full) (b : W.Bundle B) :
    W.charge (U * B.full) =
      len (W.η.cut U) * W.d B + W.charge U * W.r B := by
  have m := b.flat.mono_mul_id (mono_incl A U)
  have h := W.d_im (src_mul _ _) m
  rwa [im_mul, im_id, im_incl hu, src_incl, src_id,
    W.d_mul' _ b, W.r_sub hu, W.d_sub hu] at h

theorem charge_full_mul (a : W.Bundle A) (hu : U ≤ B.full) :
    W.charge (A.full * U) =
      W.r A * W.charge U + W.d A * len (W.η.cut U) := by
  have m := a.flat.mono_id_mul (mono_incl B U)
  have h := W.d_im (src_mul _ _) m
  rwa [im_mul, im_id, im_incl hu, src_id, src_incl,
    W.d_mul a, W.r_sub hu, W.d_sub hu] at h

private theorem refl_bundle (b : W.Bundle B) (p : 0 < W.r B)
    (h : (A * B).full = ⊥) : A.full = ⊥ := by
  have t : W.Tor (A * B) := W.tor_iff.mpr (by rw [← W.η.cut_fullT,h,W.η.cut_bot])
  have a := (W.tor_mul.mp t).resolve_right p.ne'
  have d : W.d (A * B) = 0 := by rw [d,h,W.charge.zero]
  rw [W.d_mul' _ b,a.r_eq,zero_mul,zero_add] at d
  exact a.full_eq_bot ((mul_eq_zero.mp d).resolve_right p.ne').le

private theorem refl_cut_bundle (hu : U ≤ A.full) (b : W.Bundle B) (p : 0 < W.r B)
    (h : U * B.full = ⊥) : U = ⊥ := by
  have m := b.flat.mono_mul_id (mono_incl A U)
  have e : ((A.sub U) * B).full = ⊥ := by
    apply (m.map_inj (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) bot_le).mp
    focus (rewrite [map_full, map_bot, im_mul, im_id, im_incl hu,h]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  rw [← im_incl hu, ← map_full (src_incl A U),
    W.refl_bundle b p e,map_bot]

theorem mul_full_eq_bot (hu : U ≤ A.full) (p : 0 < W.r B) :
    U * B.full = ⊥ ↔ U = ⊥ := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  obtain ⟨V,hv,t,b⟩ := W.exists_torsion B
  apply W.refl_cut_bundle hu b
  · simpa [W.r_quot hv,t]
  · focus (rewrite [← Ob.tgt_proj B V, ← (Ob.epi_proj B V).im, ← map_full (Ob.src_proj B V),
      ← map_id_mul hu, h, map_bot]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_full_le_mul_full (hu : U ≤ A.full) (hv : V ≤ A.full) (p : 0 < W.r B) :
    U * B.full ≤ V * B.full ↔ U ≤ V := by
  constructor
  · intro h
    have e := (A.proj V * B.id).map_mono h
    focus (rewrite [map_mul_id,map_mul_id,map_proj_self,Cut.bot_mul_cut,le_bot_iff,
      W.mul_full_eq_bot (A := A.quot V) _ p,map_eq_bot_iff,ker_proj hv] at e; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (rw [← Ob.tgt_proj]; exact Arr.map_le_full ..) | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
  · exact fun h => mul_le_mul_left h _

theorem full_mul_le_full_mul (hu : U ≤ A.full) (hv : V ≤ A.full) (p : 0 < W.r B) :
    B.full * U ≤ B.full * V ↔ U ≤ V := by
  have h1 : B.full * U ≤ (B.swap A).src.full := by rw [Ob.src_swap]; exact Cut.mul_le_full le_rfl hu
  have h2 : B.full * V ≤ (B.swap A).src.full := by rw [Ob.src_swap]; exact Cut.mul_le_full le_rfl hv
  rw [← (mono_swap B A).map_le_map_iff h1, map_swap_mul le_rfl hu, map_swap_mul le_rfl hv]
  exact W.mul_full_le_mul_full hu hv p

theorem full_mul_eq_bot (hu : U ≤ A.full) (p : 0 < W.r B) :
    B.full * U = ⊥ ↔ U = ⊥ := by
  simpa using W.full_mul_le_full_mul hu bot_le p

namespace Bundle
variable {W}

theorem mul_flip (h : W.Bundle (A * B)) : W.Bundle (B * A) :=
  h.of_iso (swap_on ..) (iso_swap ..)

 
theorem of_mul_left (h : W.Bundle (A * B)) (p : 0 < W.r B) : W.Bundle A := by
  rw [W.bundle_iff]
  intro U hu e
  have t := (W.tor_sub hu).mpr e
  have z := h.eq_zero_of_tor (f := A.incl U * B.id) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (t.mul_right B)
  apply (W.mul_full_eq_bot hu p).mp
  rw [← im_incl hu, ← im_id B, ← im_mul,z,im_zero]

theorem of_mul_right (h : W.Bundle (A * B)) (p : 0 < W.r A) : W.Bundle B :=
  h.mul_flip.of_mul_left p

theorem of_mul (h : W.Bundle (A * B)) (ne : (A * B).full ≠ ⊥) : W.Bundle A ∧ W.Bundle B := by
  have p := h.r_pos' ne
  rw [W.r_mul] at p
  exact ⟨h.of_mul_left (pos_of_mul_pos_right p (W.r_nonneg _)),
    h.of_mul_right (pos_of_mul_pos_left p (W.r_nonneg _))⟩

end Bundle

instance : W.C.EnoughFlat where
  cover X := by
    obtain ⟨p,t,b,e⟩ := W.exists_cover X
    exact ⟨p,t,e,b.flat⟩

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Map

open Arr Ob

variable {C D : Sheet}

namespace Splits
variable [D.Tensor]

section
variable {ι : Type 1} [Monoid ι] {P : ι → Prop} {ob : ι → D.Ob}
    (s : Splits P ob)

@[simp] theorem src_unit : s.unit.src = ob 1 := s.unit_on.src
@[simp] theorem tgt_unit : s.unit.tgt = 1 := s.unit_on.tgt
@[simp] theorem src_split (X Y) : (s.split X Y).src = ob (X * Y) := (s.split_on X Y).src
@[simp] theorem tgt_split (X Y) : (s.split X Y).tgt = ob X * ob Y := (s.split_on X Y).tgt

end

variable [Monoid C.Ob] {F : C.Map D} (s : Splits F.Dom F.ob)

def one : F.Link :=
  ⟨1, 1, s.dom_one, s.unit, s.unit_on, s.unit_iso⟩

private lemma _iso_mul {D : Sheet} [D.Tensor] {f g : D.Arr} (hf : f.Iso) (hg : g.Iso) : (f * g).Iso :=
  ⟨Arr.mono_of_left_inv (g := f.inv * g.inv) (by rw [← Arr.comp_mul_comp (by simp) (by simp), hf.inv_comp, hg.inv_comp, Arr.src_mul, Ob.id_mul]),
   Arr.epi_of_right_inv (g := f.inv * g.inv) (by rw [← Arr.comp_mul_comp (by simp) (by simp), hf.comp_inv, hg.comp_inv, Arr.tgt_mul, Ob.id_mul])⟩

def mul (l m : F.Link) : F.Link :=
  ⟨l.src * m.src, l.tgt * m.tgt, s.dom_mul l.dom m.dom,
    (Arr.comp (l.iso * m.iso) (s.split l.src m.src)), ⟨by simp [(s.split_on l.src m.src).src], by simp [l.src_iso, l.tgt_iso, m.src_iso, m.tgt_iso]⟩, Arr.Iso.comp (_iso_mul l.isIso m.isIso) (s.split_iso l.src m.src l.dom m.dom) (by simp [(s.split_on l.src m.src).tgt, l.src_iso, m.src_iso])⟩

@[simp] theorem src_one : s.one.src = 1 := rfl
@[simp] theorem tgt_one : s.one.tgt = 1 := rfl
@[simp] theorem src_mul (l m : F.Link) : (s.mul l m).src = l.src * m.src := rfl
@[simp] theorem tgt_mul (l m : F.Link) : (s.mul l m).tgt = l.tgt * m.tgt := rfl
theorem iso_one : s.one.iso = s.unit := rfl
theorem iso_mul (l m : F.Link) :
    (s.mul l m).iso = (Arr.comp (l.iso * m.iso) (s.split l.src m.src)) := rfl

theorem one_mul (l : F.Link) : s.mul s.one l = l := by
  apply Link.ext (by simp)
  focus (rewrite [iso_mul, iso_one, src_one, mul_eq_comp', tgt_unit, Link.src_iso,
    comp_assoc, split_one_mul, id_one, Monoid.one_mul, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_one (l : F.Link) : s.mul l s.one = l := by
  apply Link.ext (by simp)
  focus (rewrite [iso_mul, iso_one, src_one, mul_eq_comp, tgt_unit, Link.src_iso,
    comp_assoc, split_mul_one, id_one, Monoid.mul_one, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem mul_assoc (l m n : F.Link) : s.mul (s.mul l m) n = s.mul l (s.mul m n) := by
  apply Link.ext (Semigroup.mul_assoc l.src m.src n.src)
  rw [iso_mul, iso_mul, s.iso_mul l, iso_mul, src_mul, src_mul]
  calc
    _ = Arr.comp (l.iso * m.iso * n.iso)
        (Arr.comp (s.split l.src m.src * (F.ob n.src).id) (s.split (l.src * m.src) n.src)) := by
          focus (rewrite [← comp_assoc, ← comp_mul_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
    _ = _ := by
          focus (rewrite [split_assoc, Semigroup.mul_assoc, ← comp_assoc, ← comp_mul_comp, comp_id]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_mul_iff (l m n p : F.Link) {f g h : C.Arr}
    (tf : (Arr.On (f) (l.src) (n.src))) (tg : (Arr.On (g) (m.src) (p.src)))
    (th : (Arr.On (h) (l.src * m.src) (n.src * p.src))) :
    (s.mul l m).arr (s.mul n p) h = l.arr n f * m.arr p g ↔
      (Arr.comp (F.arr f * F.arr g) (s.split l.src m.src)) = (Arr.comp (s.split n.src p.src) (F.arr h)) := by
  focus (rewrite [← (s.mul l m).isIso.epi.cancel_iff, Link.arr_iso,
    iso_mul, iso_mul, ← comp_assoc (l.arr n f * _), ← comp_mul_comp,
    Link.arr_iso, Link.arr_iso, comp_mul_comp, comp_assoc, comp_assoc,
    Mono.cancel_iff, eq_comm]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact (_iso_mul n.isIso p.isIso).mono | exact (_iso_mul m.isIso l.isIso).mono | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem arr_swap_iff (l m : F.Link) {h : C.Arr} (t : (Arr.On (h) (l.src * m.src) (m.src * l.src))) :
    (s.mul l m).arr (s.mul m l) h = l.tgt.swap m.tgt ↔
      (Arr.comp ((F.ob l.src).swap (F.ob m.src)) (s.split l.src m.src)) = (Arr.comp (s.split m.src l.src) (F.arr h)) := by
  focus (rewrite [← (s.mul l m).isIso.epi.cancel_iff, Link.arr_iso,
    iso_mul, iso_mul, ← comp_assoc (l.tgt.swap _), swap_nat_on l.iso_on m.iso_on,
    comp_assoc, comp_assoc, Mono.cancel_iff, eq_comm]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact (_iso_mul m.isIso l.isIso).mono | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Splits

 

variable [C.Tensor] [D.Tensor] (F : C.Map D)
variable {X Y Z W : C.Ob} {f g : C.Arr}

section
variable [F.Sym]

theorem dom_one : F.Dom 1 := F.splits.dom_one
theorem dom_mul (d : F.Dom X) (e : F.Dom Y) : F.Dom (X * Y) := F.splits.dom_mul d e

theorem unit_on : (Arr.On (F.unit) (F.ob 1) (1)) := F.splits.unit_on
@[simp] theorem src_unit : F.unit.src = F.ob 1 := F.unit_on.src
@[simp] theorem tgt_unit : F.unit.tgt = 1 := F.unit_on.tgt
theorem iso_unit : F.unit.Iso := F.splits.unit_iso

theorem split_on (X Y) : (Arr.On (F.split X Y) (F.ob (X * Y)) (F.ob X * F.ob Y)) :=
  F.splits.split_on X Y
@[simp] theorem src_split (X Y) : (F.split X Y).src = F.ob (X * Y) :=
  (F.split_on X Y).src
@[simp] theorem tgt_split (X Y) : (F.split X Y).tgt = F.ob X * F.ob Y :=
  (F.split_on X Y).tgt
theorem iso_split (d : F.Dom X) (e : F.Dom Y) : (F.split X Y).Iso :=
  F.splits.split_iso X Y d e

theorem split_one_mul (d : F.Dom X) :
    (Arr.comp (F.unit * (F.ob X).id) (F.split 1 X)) = (F.ob X).id := F.splits.split_one_mul X d
theorem split_mul_one (d : F.Dom X) :
    (Arr.comp ((F.ob X).id * F.unit) (F.split X 1)) = (F.ob X).id := F.splits.split_mul_one X d

theorem split_assoc (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    (Arr.comp (F.split X Y * (F.ob Z).id) (F.split (X * Y) Z)) =
      (Arr.comp ((F.ob X).id * F.split Y Z) (F.split X (Y * Z))) :=
  F.splits.split_assoc X Y Z d e k

theorem split_nat (d : F.Dom f.src) (e : F.Dom f.tgt)
    (k : F.Dom g.src) (v : F.Dom g.tgt) :
    (Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) :=
  Sym.natural f g d e k v

theorem split_nat_on (hf : (Arr.On (f) (X) (Y))) (hg : (Arr.On (g) (Z) (W)))
    (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) (v : F.Dom W) :
    (Arr.comp (F.arr f * F.arr g) (F.split X Z)) = (Arr.comp (F.split Y W) (F.arr (f * g))) := by
  rcases hf with ⟨rfl, rfl⟩
  rcases hg with ⟨rfl, rfl⟩
  exact F.split_nat d e k v

theorem split_nat_src (hf : f.src = X) (hg : g.src = Y)
    (d : F.Dom X) (e : F.Dom f.tgt) (k : F.Dom Y) (v : F.Dom g.tgt) :
    (Arr.comp (F.arr f * F.arr g) (F.split X Y)) = (Arr.comp (F.split f.tgt g.tgt) (F.arr (f * g))) := by
  subst X Y; exact F.split_nat d e k v

theorem split_nat_tgt (hf : f.tgt = X) (hg : g.tgt = Y)
    (d : F.Dom f.src) (e : F.Dom X) (k : F.Dom g.src) (v : F.Dom Y) :
    (Arr.comp (F.arr f * F.arr g) (F.split f.src g.src)) = (Arr.comp (F.split X Y) (F.arr (f * g))) := by
  subst X Y; exact F.split_nat d e k v

theorem split_swap (d : F.Dom X) (e : F.Dom Y) :
    (Arr.comp ((F.ob X).swap (F.ob Y)) (F.split X Y)) = (Arr.comp (F.split Y X) (F.arr (X.swap Y))) :=
  Sym.swap X Y d e

namespace Link

instance : Monoid F.Link where
  one := F.splits.one
  mul := F.splits.mul
  one_mul := F.splits.one_mul
  mul_one := F.splits.mul_one
  mul_assoc := F.splits.mul_assoc

@[simp] theorem src_one : (1 : F.Link).src = 1 := rfl
@[simp] theorem tgt_one : (1 : F.Link).tgt = 1 := rfl
theorem iso_one : (1 : F.Link).iso = F.unit := rfl

theorem arr_one : (1 : F.Link).arr 1 1 = 1 := by focus (rewrite [← id_one, arr_id_of, tgt_one, id_one]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

variable {F}

@[simp] theorem src_mul (l m : F.Link) : (l * m).src = l.src * m.src := rfl
@[simp] theorem tgt_mul (l m : F.Link) : (l * m).tgt = l.tgt * m.tgt := rfl
theorem iso_mul (l m : F.Link) :
    (l * m).iso = (Arr.comp (l.iso * m.iso) (F.split l.src m.src)) := rfl

theorem arr_mul (l m n p : F.Link) (hf : (Arr.On (f) (l.src) (n.src))) (hg : (Arr.On (g) (m.src) (p.src))) :
    (l * m).arr (n * p) (f * g) = l.arr n f * m.arr p g :=
  (F.splits.arr_mul_iff l m n p hf hg (hf.mul hg)).mpr
    (F.split_nat_on hf hg l.dom n.dom m.dom p.dom)

theorem arr_swap (l m : F.Link) :
    (l * m).arr (m * l) (l.src.swap m.src) = l.tgt.swap m.tgt :=
  (F.splits.arr_swap_iff l m (swap_on ..)).mpr (F.split_swap l.dom m.dom)

theorem arr_swap_of (l m : F.Link) (h : X = l.src) (k : Y = m.src) :
    (l * m).arr (m * l) (X.swap Y) = l.tgt.swap m.tgt := by subst X Y; exact arr_swap l m

theorem cmp_mul (l m n p : F.Link) (h : l.src = n.src) (k : m.src = p.src) :
    (l * m).cmp (n * p) = l.cmp n * m.cmp p := by
  focus (rewrite [← arr_id_cmp _ _ rfl, src_mul, id_mul, arr_mul, arr_id_cmp, arr_id_cmp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

theorem commute_of_apart (l m : F.Link)
    (s : l.src.Apart m.src) (t : l.tgt.Apart m.tgt) : Commute l m := by
  apply eq_of_cmp s.eq
  focus (rewrite [← arr_id_cmp _ _ rfl, src_mul, ← s.swap, arr_swap, t.swap, tgt_mul]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Link

theorem iso_mul_link (d : F.Dom X) (e : F.Dom Y) :
    (F.link X * F.link Y).iso = F.split X Y := by
  focus (rewrite [Link.iso_mul, iso_link, iso_link, src_link, src_link, ← id_mul, id_comp]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

section
variable [F.StrictMul]

theorem unit_eq_one : F.unit = 1 := StrictMul.unit_one

theorem split_id (d : F.Dom X) (e : F.Dom Y) :
    F.split X Y = (F.ob X * F.ob Y).id := StrictMul.split_id X Y d e

theorem ob_one : F.ob 1 = 1 := by simpa using congrArg Arr.src F.unit_eq_one
theorem ob_mul (d : F.Dom X) (e : F.Dom Y) :
    F.ob (X * Y) = F.ob X * F.ob Y := by simpa using congrArg Arr.src (F.split_id d e)

theorem arr_one : F.arr 1 = 1 := by
  rw [← id_one, F.arr_id F.dom_one, ob_one, id_one]
theorem arr_mul (d : F.Dom f.src) (e : F.Dom f.tgt)
    (k : F.Dom g.src) (v : F.Dom g.tgt) :
    F.arr (f * g) = F.arr f * F.arr g := by
  have h := F.split_nat d e k v
  rw [F.split_id d k, F.split_id e v, comp_id (by simp [F.ob_mul d k]), id_comp (by simp [F.ob_mul e v])] at h
  exact h.symm

theorem arr_swap (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.swap Y) = (F.ob X).swap (F.ob Y) := by
  have h := F.split_swap d e
  rw [F.split_id d e, F.split_id e d, comp_id (by simp [F.ob_mul d e]), id_comp (by simp [F.ob_mul e d])] at h
  exact h.symm

theorem apart_ob (d : F.Dom X) (e : F.Dom Y) (h : X.Apart Y) :
    (F.ob X).Apart (F.ob Y) := by
  rw [Apart, ← F.arr_swap d e, h.swap, F.arr_id (F.dom_mul d e), F.ob_mul d e]

theorem link_one : F.link 1 = 1 := by
  apply Link.ext (by simp [F.src_link F.dom_one])
  rw [F.iso_link F.dom_one, F.ob_one, id_one, Link.iso_one, F.unit_eq_one]

theorem link_mul (d : F.Dom X) (e : F.Dom Y) :
    F.link (X * Y) = F.link X * F.link Y := by
  apply Link.ext (by simp [F.src_link (F.dom_mul d e), F.src_link d, F.src_link e])
  rw [F.iso_link (F.dom_mul d e), F.ob_mul d e, F.iso_mul_link d e, F.split_id d e]

end
end

 

omit [D.Tensor] in
theorem dom_tag [C.Tag] (d : F.Dom X) (r : ℝ) : F.Dom (X.tag r) := by
  simpa using F.dom_iso (iso_enter X r) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

variable [C.Tag] [D.Tag]

namespace Link
variable {F}

def tag (l : F.Link) (r : ℝ) : F.Link := l.step (l.src.enter r) (l.tgt.enter r)

@[simp] theorem src_tag (l : F.Link) (r : ℝ) : (l.tag r).src = l.src.tag r := by
  rw [tag, l.src_step (by simp) (by simp) (by simp) (by simp), Ob.tgt_enter]
@[simp] theorem tgt_tag (l : F.Link) (r : ℝ) : (l.tag r).tgt = l.tgt.tag r := by
  rw [tag, l.tgt_step (by simp) (by simp) (by simp) (by simp), Ob.tgt_enter]

theorem arr_enter (l : F.Link) (r : ℝ) :
    l.arr (l.tag r) (l.src.enter r) = l.tgt.enter r := by focus (rewrite [tag, arr_step]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))))
theorem arr_enter_of (l : F.Link) (h : X = l.src) (r : ℝ) :
    l.arr (l.tag r) (X.enter r) = l.tgt.enter r := by subst X; exact arr_enter ..

theorem eq_tag {l m : F.Link} {r : ℝ} (h : m.src = l.src.tag r)
    (e : l.arr m (l.src.enter r) = l.tgt.enter r) : m = l.tag r :=
  ext_epi (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (by (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done))) (e.trans (arr_enter l r).symm) (by rw [arr_enter]; (first | rfl | exact le_rfl | exact bot_le | assumption | (simp_all [Arr.on_iff, Arr.par_iff]; done)))

theorem tag_commute [F.Sym] (l m : F.Link) {r s : ℝ} (h : r ≠ s) :
    Commute (l.tag r) (m.tag s) := by
  apply commute_of_apart
  · simpa using tag_apart l.src m.src h
  · simpa using tag_apart l.tgt m.tgt h

end Link

variable [F.StrictTag]

theorem arr_enter (d : F.Dom X) (r : ℝ) :
    F.arr (X.enter r) = (F.ob X).enter r := StrictTag.enter X r d
theorem ob_tag (d : F.Dom X) (r : ℝ) :
    F.ob (X.tag r) = (F.ob X).tag r := by simpa using congrArg Arr.tgt (F.arr_enter d r)
theorem link_tag (d : F.Dom X) (r : ℝ) :
    F.link (X.tag r) = (F.link X).tag r := by
  apply Link.eq_tag (by simp [F.src_link (F.dom_tag d r), F.src_link d])
  focus (rewrite [F.src_link d, F.link_arr, F.arr_enter, F.tgt_link]; all_goals (try (first | rfl | exact le_rfl | exact bot_le | assumption | exact F.dom_tag d r | (simp_all [Arr.on_iff, Arr.par_iff]; done))))

end Conjectures.Bsd.SeedC03.Sheet.Map

end
