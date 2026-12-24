import Conjectures.Bsd.ClosureRadcomStrongBuildTheory.Step9

-- Adapted from OpenAI math RADCOM under Apache 2.0, revised for SeedC03 and version 4.36.
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
theorem Conjectures.Bsd.SeedC03.Sheet.Slice.ext {C : Sheet} {s t : C.Slice}
    (a : s.host = t.host) (b : s.mid = t.mid) (c : s.obj = t.obj)
    (d : s.i = t.i) (e : s.p = t.p) : s = t := by
  cases s
  cases t
  simp_all
section
namespace Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} (F : C.Map D)

def slice (s : C.Slice) : D.Slice :=
  ⟨F.ob s.host, F.ob s.mid, F.ob s.obj, F.arr s.i, F.arr s.p⟩

structure SliceDom (s : C.Slice) : Prop where
  host : F.Dom s.host
  mid : F.Dom s.mid
  obj : F.Dom s.obj

@[simp] theorem host_slice (s : C.Slice) :
    (F.slice s).host = F.ob s.host := rfl

@[simp] theorem mid_slice (s : C.Slice) :
    (F.slice s).mid = F.ob s.mid := rfl

@[simp] theorem obj_slice (s : C.Slice) :
    (F.slice s).obj = F.ob s.obj := rfl

@[simp] theorem i_slice (s : C.Slice) :
    (F.slice s).i = F.arr s.i := rfl

@[simp] theorem p_slice (s : C.Slice) :
    (F.slice s).p = F.arr s.p := rfl

end Conjectures.Bsd.SeedC03.Sheet.Map
end
-- Cat.Slice.Basic
section
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {f' g' : C.Arr}

theorem Span.exists_mid (h : Span s t f) :
    ∃ a, ((Arr.On (a)  (s.mid)  (t.mid))) ∧ (Arr.comp (f)  (s.i)) = (Arr.comp (t.i)  (a)) := by
  have hi : ((Arr.comp (f)  (s.i))).im ≤ t.i.im := by rw [Arr.im_comp]; exact h.hi
  have ht : ((Arr.comp (f)  (s.i))).tgt = t.i.tgt := h.arr.tgt.trans h.tgt.i.tgt.symm
  obtain ⟨a, ha, e⟩ := (Arr.exists_comp_eq_iff h.tgt.mono ht).mpr hi
  rw [Arr.src_comp, h.src.i.src, h.tgt.i.src] at ha
  exact ⟨a, ha, e.symm⟩

theorem Span.exists_over (h : Span s t f) : ∃ g, Over s t f g := by
  obtain ⟨a, ha, e⟩ := h.exists_mid
  have hs : ((Arr.comp (t.p)  (a))).src = s.p.src := ha.src.trans h.src.p.src.symm
  have hv : a.map s.p.ker ≤ t.p.ker := by
    rw [← h.tgt.mono.map_le_map_iff, ← Arr.map_comp, ← e, Arr.map_comp]
    · exact h.lo
    rw [h.tgt.i.src, ← ha.tgt]
    exact Arr.map_le_full _ _
  have hk : s.p.ker ≤ ((Arr.comp (t.p)  (a))).ker := by
    rw [Arr.ker_comp (ha.tgt.trans h.tgt.p.src.symm), ← Arr.map_le_iff_le_comap]
    · exact hv
    rw [ha.src, ← h.src.p.src]
    exact s.p.ker_le_full
  obtain ⟨g, hg, r⟩ := (Arr.exists_eq_comp_iff h.src.epi hs).mpr hk
  rw [h.src.p.tgt, Arr.tgt_comp, h.tgt.p.tgt] at hg
  exact ⟨g, h.src, h.tgt, h.arr, hg, a, ha, e, r⟩

theorem Span.overH (h : Span s t f) : Over s t f (s.act t f) :=
  (actChoice s t f).2 h.exists_over

namespace Over

theorem rel (h : Over s t f g) (r : s.Rel x y) : t.Rel (f x) (g y) := by
  obtain ⟨a, ha, e₁, e₂⟩ := h.sq
  obtain ⟨z, _, rfl, rfl⟩ := r
  exact ⟨a z, ha.apply_mem _, Arr.congr_apply e₁.symm z, Arr.congr_apply e₂.symm z⟩

theorem unique (h : Over s t f g) (h' : Over s t f g') : g = g' := by
  apply h.obj.ext h'.obj
  intro y hy
  obtain ⟨x, r⟩ := h.src.exists_rel hy
  exact h.tgt.unique (h.rel r) (h'.rel r)

end Over

private theorem span_of_rel (hs : s.Valid) (ht : t.Valid) (hf : (Arr.On (f)  (s.host)  (t.host)))
    (h : ∀ x y, s.Rel x y → t.Rel (f x) (g y)) : Span s t f := by
  refine ⟨hs, ht, hf, Arr.map_le_iff.mpr ?_, Arr.map_le_iff.mpr ?_⟩
  · intro x hx
    rw [ht.mem_lo, ← map_zero g.run]
    exact h _ _ (hs.mem_lo.mp hx)
  · intro x hx
    obtain ⟨_, r⟩ := hs.mem_hi.mp hx
    exact (h _ _ r).hi

theorem Over.span (h : Over s t f g) : Span s t f :=
  span_of_rel (g := g) h.src h.tgt h.arr fun _ _ => h.rel

theorem Over.act (h : Over s t f g) : s.act t f = g := h.span.overH.unique h

theorem Valid.overH (hs : s.Valid) (ht : t.Valid) (hf : (Arr.On (f)  (s.host)  (t.host)))
    (hg : (Arr.On (g)  (s.obj)  (t.obj)))
    (h : ∀ x y, s.Rel x y → t.Rel (f x) (g y)) : Over s t f g := by
  obtain ⟨g', h'⟩ := (span_of_rel hs ht hf h).exists_over
  suffices g = g' by rwa [this]
  apply hg.ext h'.obj
  intro y hy
  obtain ⟨x, r⟩ := hs.exists_rel hy
  exact ht.unique (h _ _ r) (h'.rel r)

theorem Valid.over_id (hs : s.Valid) : Over s s s.host.id s.obj.id :=
  hs.overH hs ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun x y r => by
    rwa [Ob.id_apply (hs.host_mem r), Ob.id_apply (hs.obj_mem r)]

theorem Valid.over_zero (hs : s.Valid) (ht : t.Valid) :
    Over s t (s.host.zero t.host) (s.obj.zero t.obj) :=
  hs.overH ht ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ _ => t.rel_zero

theorem Over.comp (h' : Over t u f' g') (h : Over s t f g) : Over s u ((Arr.comp (f')  (f))) ((Arr.comp (g')  (g))) :=
  h.src.overH h'.tgt (h'.arr.comp h.arr) (h'.obj.comp h.obj) fun _ _ r => h'.rel (h.rel r)

theorem Over.neg (h : Over s t f g) : Over s t (-f) (-g) :=
  h.src.overH h.tgt h.arr.neg h.obj.neg fun _ _ r => (h.rel r).neg

theorem Over.add (h : Over s t f g) (h' : Over s t f' g') : Over s t (f+f') (g+g') := by
  refine h.src.overH h.tgt ⟨h.arr.src,h.arr.tgt⟩ ⟨h.obj.src,h.obj.tgt⟩ fun _ _ r => ?_
  rw [Arr.add_apply (h.arr.par h'.arr), Arr.add_apply (h.obj.par h'.obj)]
  exact (h.rel r).add (h'.rel r)

theorem Over.sub (h : Over s t f g) (h' : Over s t f' g') : Over s t (f-f') (g-g') :=
  h.add h'.neg

theorem over_whole (h : (Arr.On (f)  (X)  (Y))) : Over X.whole Y.whole f f := by
  refine X.valid_whole.overH Y.valid_whole h h fun _ _ r => ?_
  rw [Ob.rel_whole_iff] at *
  exact ⟨by rw [r.1], h.apply_mem _⟩

theorem Valid.over_mid (h : s.Valid) : Over s.mid.whole s s.i s.p := by
  refine s.mid.valid_whole.overH h h.i h.p fun _ _ r => ?_
  obtain ⟨rfl, _⟩ := Ob.rel_whole_iff.mp r
  exact h.rel _

namespace Over

variable (h : Over s t f g)
include h

theorem map_push (hu : U ≤ s.hi) : g.map (s.push U) = t.push (f.map U) := by
  apply Cut.ext
  intro y
  rw [Arr.mem_map, h.tgt.mem_push]
  constructor
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨x, hx, r⟩ := h.src.mem_push.mp hx
    exact ⟨f x, f.mem_map_of_mem hx, h.rel r⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, r⟩
    obtain ⟨z, rz⟩ := h.src.mem_hi.mp (hu hx)
    exact ⟨z, h.src.mem_push.mpr ⟨x, hx, rz⟩, h.tgt.unique (h.rel rz) r⟩

theorem map_eq_push (U : C.Cut) : g.map U = t.push (f.map (s.pull U)) := by
  rw [← h.map_push (s.pull_le_hi _), h.src.push_pull', ← h.obj.src, Arr.map_inf_src]

theorem map_le_iff : g.map U ≤ V ↔ f.map (s.pull U) ≤ t.pull V := by
  rw [h.map_eq_push, h.tgt.push_le_iff ((f.map_mono (s.pull_le_hi U)).trans h.span.hi)]

theorem im : g.im = t.push (f.map s.hi) := by
  rw [Arr.im, h.map_eq_push, h.obj.src, h.src.pull_full]

theorem pull_map (U : C.Cut) : t.pull (g.map U) = f.map (s.pull U) ⊔ t.lo := by
  rw [h.map_eq_push, h.tgt.pull_push',
    inf_eq_left.mpr ((f.map_mono (s.pull_le_hi U)).trans h.span.hi)]

theorem pull_im : t.pull g.im = f.map s.hi ⊔ t.lo := by
  rw [h.im, h.tgt.pull_push', inf_eq_left.mpr h.span.hi]

theorem pull_comap (V : C.Cut) :
    s.pull (g.comap V) = f.comap (t.pull V) ⊓ s.hi := by
  apply Cut.ext
  intro x
  rw [h.src.mem_pull, Cut.mem_inf, Arr.mem_comap, h.arr.src]
  constructor
  · rintro ⟨y, ⟨_, hy⟩, r⟩
    exact ⟨⟨h.src.host_mem r, (h.tgt.mem_pull_iff (h.rel r)).mpr hy⟩, r.hi⟩
  · rintro ⟨⟨_, hx⟩, hi⟩
    obtain ⟨y, r⟩ := h.src.mem_hi.mp hi
    have hy : y ∈ g.src.full := by rw [h.obj.src]; exact h.src.obj_mem r
    exact ⟨y, ⟨hy, (h.tgt.mem_pull_iff (h.rel r)).mp hx⟩, r⟩

theorem comap_eq_push (V : C.Cut) : g.comap V = s.push (f.comap (t.pull V)) := by
  have hu : g.comap V ≤ s.obj.full := by rw [← h.obj.src]; exact g.comap_le_full V
  rw [← h.src.push_pull hu, h.pull_comap, h.src.push_inf_hi]

theorem pull_ker : s.pull g.ker = f.comap t.lo ⊓ s.hi := h.pull_comap ⊥

theorem ker : g.ker = s.push (f.comap t.lo) := h.comap_eq_push ⊥

theorem mono_iff : g.Mono ↔ f.comap t.lo ⊓ s.hi ≤ s.lo := by
  have hu : g.ker ≤ s.obj.full := by rw [← h.obj.src]; exact g.ker_le_full
  rw [Arr.Mono, ← le_bot_iff, ← h.src.pull_le_pull_iff hu, h.pull_ker, pull_bot]

theorem epi_iff : g.Epi ↔ t.hi ≤ f.map s.hi ⊔ t.lo := by
  rw [Arr.Epi, le_antisymm_iff, and_iff_right g.im_le_full, h.obj.tgt,
    ← h.tgt.pull_le_pull_iff le_rfl, h.pull_im, h.tgt.pull_full]

theorem zero_iff : g = s.obj.zero t.obj ↔ f.map s.hi ≤ t.lo := by
  rw [Arr.eq_zero_iff_im h.obj, h.im, h.tgt.push_eq_bot_iff h.span.hi]

theorem iso (m : f.Mono) (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    g.Iso := by
  constructor
  · rw [h.mono_iff, ← lo, m.comap_map]
    · exact inf_le_left
    rw [h.arr.src]; exact h.src.lo_le
  · rw [h.epi_iff, hi]
    exact le_sup_left

end Over

theorem Valid.span_id (hs : s.Valid) (ht : t.Valid) (e : s.host = t.host)
    (lo : s.lo ≤ t.lo) (hi : s.hi ≤ t.hi) : Span s t s.host.id := by
  refine ⟨hs, ht, ⟨rfl,e⟩, ?_, ?_⟩
  · rwa [Ob.map_id, inf_eq_left.mpr hs.lo_le]
  · rwa [Ob.map_id, inf_eq_left.mpr hs.hi_le]

namespace Over

variable (h : Over s t X.id g)
include h

theorem host_src : X = s.host := h.arr.src

theorem host_tgt : X = t.host := h.arr.tgt

theorem lo : s.lo ≤ t.lo := by
  have e := h.span.lo
  rwa [h.host_src, Ob.map_id, inf_eq_left.mpr h.src.lo_le] at e

theorem hi : s.hi ≤ t.hi := by
  have e := h.span.hi
  rwa [h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le] at e

theorem pull_map_id (U : C.Cut) : t.pull (g.map U) = s.pull U ⊔ t.lo := by
  rw [h.pull_map, h.host_src, Ob.map_id, inf_eq_left.mpr (h.src.pull_le _)]

theorem pull_comap_id (U : C.Cut) : s.pull (g.comap U) = t.pull U ⊓ s.hi := by
  rw [h.pull_comap, h.host_tgt, Ob.comap_id, inf_eq_left.mpr (h.tgt.pull_le _)]

theorem map_eq_push_id (U : C.Cut) : g.map U = t.push (s.pull U) := by
  rw [h.map_eq_push, h.host_src, Ob.map_id, inf_eq_left.mpr (h.src.pull_le _)]

theorem comap_eq_push_id (U : C.Cut) : g.comap U = s.push (t.pull U) := by
  rw [h.comap_eq_push, h.host_tgt, Ob.comap_id, inf_eq_left.mpr (h.tgt.pull_le _)]

theorem im_id : g.im = t.push s.hi := by
  rw [h.im, h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le]

theorem ker_id : g.ker = s.push t.lo := h.comap_eq_push_id ⊥

theorem mono_id_iff : g.Mono ↔ t.lo ⊓ s.hi ≤ s.lo := by
  rw [h.mono_iff, h.host_tgt, Ob.comap_id, inf_eq_left.mpr h.tgt.lo_le]

theorem epi_id_iff : g.Epi ↔ t.hi ≤ s.hi ⊔ t.lo := by
  rw [h.epi_iff, h.host_src, Ob.map_id, inf_eq_left.mpr h.src.hi_le]

theorem mono_id (lo : s.lo = t.lo) : g.Mono :=
  h.mono_id_iff.mpr (inf_le_left.trans lo.ge)

theorem epi_id (hi : s.hi = t.hi) : g.Epi :=
  h.epi_id_iff.mpr (hi.ge.trans le_sup_left)

theorem iso_id (lo : s.lo = t.lo) (hi : s.hi = t.hi) : g.Iso :=
  ⟨h.mono_id lo, h.epi_id hi⟩

theorem exact (k : Over t u Y.id g') (mid : s.hi = u.lo) : Exact g g' := by
  refine ⟨h.obj.tgt.trans k.obj.src.symm, ?_⟩
  rw [h.im_id, k.ker_id, mid]

theorem shortExact (k : Over t u Y.id g') (lo : s.lo = t.lo) (mid : s.hi = u.lo)
    (hi : t.hi = u.hi) : ShortExact g g' :=
  ⟨h.exact k mid, h.mono_id lo, k.epi_id hi⟩

theorem id_comp (h' : Over u s f g') : Over u t f ((Arr.comp (g)  (g'))) := by
  have e := h.comp h'
  rwa [Arr.id_comp (h'.arr.tgt.trans h.host_src.symm)] at e

end Over

theorem Over.comp_id (h : Over t u f g) (h' : Over s t X.id g') :
    Over s u f ((Arr.comp (g)  (g'))) := by
  have e := h.comp h'
  rwa [Arr.comp_id (h.arr.src.trans h'.host_tgt.symm)] at e

theorem Valid.exists_over_iso (hs : s.Valid) (ht : t.Valid) (e : s.host = t.host)
    (lo : s.lo = t.lo) (hi : s.hi = t.hi) : ∃ g, Over s t s.host.id g ∧ g.Iso := by
  obtain ⟨g, hg⟩ := (hs.span_id ht e lo.le hi.le).exists_over
  exact ⟨g, hg, hg.iso_id lo hi⟩

theorem Valid.over_slice [C.Ab] (hs : s.Valid) :
    ∃ g, Over s (s.host.slice s.lo s.hi) s.host.id g ∧ g.Iso :=
  hs.exists_over_iso (Ob.valid_slice _ _ _) rfl
    (Ob.lo_slice s.lo_le_hi hs.hi_le).symm (Ob.hi_slice hs.hi_le).symm

theorem Span.comp (h' : Span t u f') (h : Span s t f) : Span s u ((Arr.comp (f')  (f))) :=
  (h'.overH.comp h.overH).span

theorem Span.act_comp (h' : Span t u f') (h : Span s t f) :
    s.act u ((Arr.comp (f')  (f))) = (Arr.comp (t.act u f')  (s.act t f)) :=
  (h'.overH.comp h.overH).act

theorem Valid.same (h : s.Valid) : Same s s := ⟨h,h,rfl,rfl,rfl⟩

namespace Same

theorem symm (h : Same s t) : Same t s :=
  ⟨h.tgt,h.src,h.host.symm,h.obj.symm,h.rel.symm⟩

theorem trans (h : Same s t) (k : Same t u) : Same s u :=
  ⟨h.src,k.tgt,h.host.trans k.host,h.obj.trans k.obj,h.rel.trans k.rel⟩

theorem pull (h : Same s t) (U : C.Cut) : s.pull U = t.pull U := by
  exact Cut.ext fun x => by rw [h.src.mem_pull, h.tgt.mem_pull, h.rel]

theorem push (h : Same s t) (U : C.Cut) : s.push U = t.push U := by
  exact Cut.ext fun x => by rw [h.src.mem_push, h.tgt.mem_push, h.rel]

theorem lo (h : Same s t) : s.lo = t.lo := h.pull ⊥

theorem hi (h : Same s t) : s.hi = t.hi := by
  rw [← h.src.pull_full, ← h.tgt.pull_full, h.pull, h.obj]

theorem overH (h : Same s t) : Over s t s.host.id s.obj.id := by
  refine h.src.overH h.tgt ⟨rfl,h.host⟩ ⟨rfl,h.obj⟩ fun x y r => ?_
  rwa [Ob.id_apply (h.src.host_mem r), Ob.id_apply (h.src.obj_mem r), ← h.rel]
end Same

theorem Over.replace_src (h : Over s t f g) (k : Same s u) : Over u t f g := by
  have e := h.comp_id k.symm.overH
  rwa [Arr.comp_id (h.obj.src.trans k.obj)] at e

theorem Over.replace_tgt (h : Over s t f g) (k : Same t u) : Over s u f g := by
  have e := k.overH.id_comp h
  rwa [Arr.id_comp h.obj.tgt] at e

theorem Over.same (h : Over s t X.id Y.id) (hi : s.hi = t.hi) : Same s t := by
  have yo : Y = s.obj := h.obj.src
  refine ⟨h.src, h.tgt, h.host_src.symm.trans h.host_tgt,
    h.obj.src.symm.trans h.obj.tgt, ?_⟩
  have fwd {x y} (r : s.Rel x y) : t.Rel x y := by
    have e := h.rel r
    rwa [h.host_src, yo, Ob.id_apply (h.src.host_mem r), Ob.id_apply (h.src.obj_mem r)] at e
  funext x y
  apply propext
  refine ⟨fwd, fun r => ?_⟩
  obtain ⟨z, rz⟩ := h.src.mem_hi.mp (hi.ge r.hi)
  exact (h.tgt.unique (fwd rz) r) ▸ rz

theorem Over.inv (h : Over s t f g) (hf : f.Iso) (hg : g.Iso)
    (hi : f.map s.hi = t.hi) : Over t s f.inv g.inv := by
  refine h.tgt.overH h.src (by simp [h.arr.src,h.arr.tgt])
    (by simp [h.obj.src,h.obj.tgt]) ?_
  intro x y r
  obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp (hi.ge r.hi)
  obtain ⟨z, rz⟩ := h.src.mem_hi.mp hx
  have hx : x ∈ f.src.full := by rw [h.arr.src]; exact h.src.host_mem rz
  have hz : z ∈ g.src.full := by rw [h.obj.src]; exact h.src.obj_mem rz
  rwa [hf.inv_apply_apply hx, h.tgt.unique r (h.rel rz), hg.inv_apply_apply hz]

theorem Over.inv_id (h : Over s t X.id g) (hg : g.Iso)
    (hi : s.hi = t.hi) : Over t s X.id g.inv := by
  have e : X.id.inv = X.id :=
    X.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)
  rw [← e]
  apply h.inv X.iso_id hg
  rwa [Ob.map_id, h.host_src, inf_eq_left.mpr h.src.hi_le]

end Conjectures.Bsd.SeedC03.Sheet.Slice
end
-- Cat.Slice.Flatten
section
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {s' t' u' v : C.Slice} {k : C.Arr}

@[simp] theorem host_thenDo (s t : C.Slice) : (s.thenDo t).host = s.host := rfl
@[simp] theorem obj_thenDo (s t : C.Slice) : (s.thenDo t).obj = t.obj := rfl

namespace Flatten

variable (h : Flatten s t u)
include h

theorem pull (U : C.Cut) : u.pull U = s.pull (t.pull U) := by
  apply Cut.ext
  intro x
  simp only [h.tot.mem_pull, h.fst.mem_pull, h.snd.mem_pull, h.rel]
  constructor
  · rintro ⟨z, hz, y, r, r'⟩; exact ⟨y, ⟨z, hz, r'⟩, r⟩
  · rintro ⟨y, ⟨z,hz,r'⟩, r⟩; exact ⟨z, hz, y, r, r'⟩

theorem push (U : C.Cut) : u.push U = t.push (s.push U) := by
  apply Cut.ext
  intro z
  simp only [h.tot.mem_push, h.fst.mem_push, h.snd.mem_push, h.rel]
  constructor
  · rintro ⟨x,hx,y,r,r'⟩; exact ⟨y, ⟨x,hx,r⟩, r'⟩
  · rintro ⟨y,⟨x,hx,r⟩,r'⟩; exact ⟨x,hx,y,r,r'⟩

theorem lo : u.lo = s.pull t.lo := h.pull ⊥

theorem hi : u.hi = s.pull t.hi := by
  rw [← h.tot.pull_full, h.pull, h.obj, h.snd.pull_full]

theorem lo_le : s.lo ≤ u.lo := h.lo.symm ▸ s.lo_le_pull _

theorem hi_le : u.hi ≤ s.hi := h.hi.symm ▸ s.pull_le_hi _

theorem same (h' : Flatten s t u') : Same u u' := by
  refine ⟨h.tot,h'.tot,h.host.trans h'.host.symm,h.obj.trans h'.obj.symm,?_⟩
  funext x z
  exact propext ((h.rel _ _).trans (h'.rel _ _).symm)

theorem overH (h' : Flatten s' t' u') (l : Over s s' f g) (r : Over t t' g k) :
    Over u u' f k := by
  refine h.tot.overH h'.tot (by rw [h.host,h'.host]; exact l.arr)
    (by rw [h.obj,h'.obj]; exact r.obj) ?_
  intro x z
  rw [h.rel, h'.rel]
  rintro ⟨y, h₁, h₂⟩
  exact ⟨g y, l.rel h₁, r.rel h₂⟩

theorem over_right (h' : Flatten s' t' u') (l : Over s s' f g) (tot : Over u u' f k) :
    Over t t' g k := by
  refine h.snd.overH h'.snd (by rw [← h.mid, ← h'.mid]; exact l.obj)
    (by rw [← h.obj, ← h'.obj]; exact tot.obj) ?_
  intro y z r
  obtain ⟨x, rx⟩ := h.fst.exists_rel (y := y) (by rw [h.mid]; exact h.snd.host_mem r)
  have rt := tot.rel ((h.rel _ _).mpr ⟨_, rx, r⟩)
  obtain ⟨_, ry, rz⟩ := (h'.rel _ _).mp rt
  exact h'.fst.unique ry (l.rel rx) ▸ rz

theorem replace (l : Same s s') (r : Same t t') (tot : Same u u') : Flatten s' t' u' := by
  exact ⟨l.tgt, r.tgt, tot.tgt, tot.host.symm.trans (h.host.trans l.host),
    l.obj.symm.trans (h.mid.trans r.host), tot.obj.symm.trans (h.obj.trans r.obj),
    fun x z => by rw [← tot.rel, h.rel, l.rel, r.rel]⟩
end Flatten

structure SubFlat (s t u : C.Slice) : Prop where
  fst : s.Valid
  snd : t.Valid
  tot : u.Valid
  host : u.host = s.host
  mid : s.obj = t.host
  obj : u.obj = t.obj
  rel {x z} : u.Rel x z → ∃ y, s.Rel x y ∧ t.Rel y z

theorem Flatten.sub (h : Flatten s t u) : SubFlat s t u :=
  ⟨h.fst, h.snd, h.tot, h.host, h.mid, h.obj, fun {_ _} => (h.rel _ _).mp⟩

namespace SubFlat

theorem hi (h : SubFlat s t u) : u.hi ≤ s.pull t.hi := by
  intro x hx
  obtain ⟨z, r⟩ := h.tot.mem_hi.mp hx
  obtain ⟨y, ry, rz⟩ := h.rel r
  exact h.fst.mem_pull.mpr ⟨y, rz.hi, ry⟩

theorem flat (h : SubFlat s t u) (hi : s.pull t.hi ≤ u.hi) : Flatten s t u := by
  refine ⟨h.fst,h.snd,h.tot,h.host,h.mid,h.obj, fun x z => ⟨h.rel, ?_⟩⟩
  rintro ⟨y, ry, rz⟩
  obtain ⟨z', r⟩ := h.tot.mem_hi.mp (hi (h.fst.mem_pull.mpr ⟨y, rz.hi, ry⟩))
  obtain ⟨_, ry', rz'⟩ := h.rel r
  cases h.fst.unique ry ry'
  exact h.snd.unique rz' rz ▸ r

theorem overH (h : SubFlat s t u) (h' : Flatten s' t' u') (l : Over s s' f g)
    (r : Over t t' g k) : Over u u' f k := by
  refine h.tot.overH h'.tot (by rw [h.host,h'.host]; exact l.arr)
    (by rw [h.obj,h'.obj]; exact r.obj) ?_
  intro _ _ hx
  obtain ⟨y, h₁, h₂⟩ := h.rel hx
  exact (h'.rel _ _).mpr ⟨g y, l.rel h₁, r.rel h₂⟩

theorem over_id (h : SubFlat s t u) (h' : Flatten s t u') :
    Over u u' u.host.id u.obj.id := by
  rw [h.host,h.obj]
  refine h.overH h' h.fst.over_id ?_
  rw [h.mid]; exact h.snd.over_id

theorem of_witness (hu : u.Valid)
    (l : Over u.mid.whole s u.i g) (r : Over u.mid.whole t g u.p) :
    SubFlat s t u := by
  refine ⟨l.tgt, r.tgt, hu, hu.i.tgt.symm.trans l.arr.tgt,
    l.obj.tgt.symm.trans r.arr.tgt, hu.p.tgt.symm.trans r.obj.tgt, ?_⟩
  rintro _ _ ⟨x, hx, rfl, rfl⟩
  have rx := Ob.rel_whole_iff.mpr ⟨rfl,hx⟩
  exact ⟨g x, l.rel rx, r.rel rx⟩

theorem witness (h : SubFlat s t u) :
    ∃ g, Over u.mid.whole s u.i g ∧ Over u.mid.whole t g u.p := by
  have sp : Span u.mid.whole s u.i := by
    refine ⟨u.mid.valid_whole,h.fst,⟨h.tot.i.src,h.tot.i.tgt.trans h.host⟩,?_,?_⟩
    · simp
    · exact (Arr.map_le_im _ _).trans (h.hi.trans (s.pull_le_hi _))
  obtain ⟨g, l⟩ := sp.exists_over
  refine ⟨g,l,u.mid.valid_whole.overH h.snd
    ⟨l.obj.src,l.obj.tgt.trans h.mid⟩ ⟨h.tot.p.src,h.tot.p.tgt.trans h.obj⟩ ?_⟩
  intro x y r
  have rx := l.rel r
  obtain ⟨rfl, _⟩ := Ob.rel_whole_iff.mp r
  obtain ⟨_,ry,rz⟩ := h.rel (h.tot.rel x)
  exact h.fst.unique ry rx ▸ rz

end SubFlat

theorem Valid.flatten [C.Reg] (hs : s.Valid) (ht : t.Valid) (mid : s.obj = t.host) :
    Flatten s t (s.thenDo t) := by
  apply flatten_thenDo_of_exists
  let X := s.host.sub (s.pull t.hi)
  let i := s.host.incl (s.pull t.hi)
  have ii : (Arr.On (i)  (X)  (s.host)) := Ob.incl_on _ _
  have hi : i.im = s.pull t.hi := Ob.im_incl (hs.pull_le _)
  have l : Span X.whole s i := by
    refine ⟨X.valid_whole,hs,ii,by simp,?_⟩
    exact (i.map_le_im _).trans (hi.le.trans (s.pull_le_hi _))
  obtain ⟨g, l⟩ := l.exists_over
  have hg : g.im = t.hi := by
    rw [l.im, Ob.hi_whole, Arr.map_full ii.src, hi, hs.push_pull]
    rw [mid]; exact ht.hi_le
  have r : Span X.whole t g :=
    ⟨X.valid_whole, ht, ⟨l.obj.src,l.obj.tgt.trans mid⟩, by simp,
      (g.map_le_im _).trans hg.le⟩
  obtain ⟨p,r⟩ := r.exists_over
  let u : C.Slice := ⟨s.host,X,t.obj,i,p⟩
  have epi : p.Epi := by
    rw [r.epi_iff, Ob.hi_whole, Arr.map_full (show g.src = X from r.arr.src),hg]
    exact le_sup_left
  have hu : u.Valid := ⟨ii,r.obj,Ob.mono_incl _ _,epi⟩
  exact ⟨u, (SubFlat.of_witness hu l r).flat hi.ge⟩

theorem Over.thenDo [C.Reg] (l : Over s s' f g) (r : Over t t' g k) :
    Over (s.thenDo t) (s'.thenDo t') f k :=
  (l.src.flatten r.src (l.obj.src.symm.trans r.arr.src)).overH
    (l.tgt.flatten r.tgt (l.obj.tgt.symm.trans r.arr.tgt)) l r

theorem Valid.whole_flatten (h : s.Valid) : Flatten s.host.whole s s := by
  refine ⟨Ob.valid_whole _, h, h, rfl,rfl,rfl, fun x z => ?_⟩
  simp only [Ob.rel_whole_iff]
  exact ⟨fun r => ⟨x, ⟨rfl,h.host_mem r⟩, r⟩, by rintro ⟨_,⟨rfl,_⟩,r⟩; exact r⟩

theorem Valid.flatten_whole (h : s.Valid) : Flatten s s.obj.whole s := by
  refine ⟨h, Ob.valid_whole _, h, rfl,rfl,rfl, fun x z => ?_⟩
  simp only [Ob.rel_whole_iff]
  exact ⟨fun r => ⟨z, r, rfl, h.obj_mem r⟩, by rintro ⟨_,r,rfl,_⟩; exact r⟩

theorem Flatten.assoc (l : Flatten s t s') (r : Flatten t u t') :
    Flatten s' u v ↔ Flatten s t' v := by
  constructor
  · intro h
    refine ⟨l.fst,r.tot,h.tot,h.host.trans l.host,l.mid.trans r.host.symm,
      h.obj.trans r.obj.symm, fun _ _ => ?_⟩
    simp only [h.rel,l.rel,r.rel]
    constructor
    · rintro ⟨z,⟨y,a,b⟩,c⟩; exact ⟨y,a,z,b,c⟩
    · rintro ⟨y,a,z,b,c⟩; exact ⟨z,⟨y,a,b⟩,c⟩
  · intro h
    refine ⟨l.tot,r.snd,h.tot,h.host.trans l.host.symm,l.obj.trans r.mid,
      h.obj.trans r.obj, fun _ _ => ?_⟩
    simp only [h.rel,l.rel,r.rel]
    constructor
    · rintro ⟨y,a,z,b,c⟩; exact ⟨z,⟨y,a,b⟩,c⟩
    · rintro ⟨z,⟨y,a,b⟩,c⟩; exact ⟨y,a,z,b,c⟩

theorem Valid.exists_flatten [C.Reg] (hs : s.Valid) (hu : u.Valid)
    (e : u.host = s.host) (lo : s.lo ≤ u.lo) (hi : u.hi ≤ s.hi) :
    ∃ t, Flatten s t u := by
  have sp : Span u.mid.whole s u.i :=
    ⟨Ob.valid_whole _, hs, ⟨hu.i.src,hu.i.tgt.trans e⟩, by simp,
      (u.i.map_le_im _).trans hi⟩
  obtain ⟨g,hg⟩ := sp.exists_over
  have kg : g.ker ≤ u.p.ker := by
    rw [hg.ker, Ob.push_whole, ← hu.comap_lo]
    exact inf_le_left.trans (u.i.comap_mono lo)
  let j := s.obj.incl g.im
  have jmono : j.Mono := Ob.mono_incl _ _
  have ji : j.im = g.im := Ob.im_incl (by rw [← hg.obj.tgt]; exact g.im_le_full)
  have jt : j.tgt = s.obj := Ob.tgt_incl _ _
  obtain ⟨b,hb,bg⟩ := (Arr.exists_comp_eq_iff jmono (hg.obj.tgt.trans jt.symm)).mpr ji.ge
  have bs : b.src = u.mid := hb.src.trans hg.obj.src
  have epi : b.Epi := by
    have he : j.map b.im = j.im := by rw [← Arr.im_comp, bg, ji]
    rw [Arr.Epi, hb.tgt, ← jmono.map_inj _ le_rfl]
    · exact he
    rw [← hb.tgt]; exact b.im_le_full
  have kb : b.ker ≤ u.p.ker := by
    rw [← jmono.ker_comp hb.tgt, bg]
    exact kg
  obtain ⟨p,hp,bp⟩ := (Arr.exists_eq_comp_iff epi (hu.p.src.trans bs.symm)).mpr kb
  have pe : p.Epi := Arr.Epi.of_comp (f := b) (by rw [bp]; exact hu.epi)
  let t : C.Slice := ⟨s.obj,j.src,u.obj,j,p⟩
  have ht : t.Valid :=
    ⟨⟨rfl,jt⟩,⟨hp.src.trans hb.tgt,hp.tgt.trans hu.p.tgt⟩,jmono,pe⟩
  have r : Over u.mid.whole t g u.p :=
    ⟨Ob.valid_whole _, ht, hg.obj, hu.p, b, ⟨bs,hb.tgt⟩,
      (Arr.comp_id (show g.src = u.mid from hg.obj.src)).trans bg.symm,
      (Arr.comp_id hu.p.src).trans bp.symm⟩
  refine ⟨t, (SubFlat.of_witness hu hg r).flat ?_⟩
  change s.pull j.im ≤ u.hi
  rw [ji, hg.pull_im]
  exact sup_le (u.i.map_le_im _) (lo.trans u.lo_le_hi)

end Conjectures.Bsd.SeedC03.Sheet.Slice
end
-- Cat.Slice.Plus
section
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {f' g' : C.Arr} {s' t' u' : C.Slice}

@[simp] theorem host_plus (s t : C.Slice) :
    ((HasPlus.plus (s)  (t))).host = (HasPlus.plus (s.host)  (t.host)) := rfl

@[simp] theorem mid_plus (s t : C.Slice) :
    ((HasPlus.plus (s)  (t))).mid = (HasPlus.plus (s.mid)  (t.mid)) := rfl

@[simp] theorem obj_plus (s t : C.Slice) :
    ((HasPlus.plus (s)  (t))).obj = (HasPlus.plus (s.obj)  (t.obj)) := rfl

@[simp] theorem i_plus (s t : C.Slice) :
    ((HasPlus.plus (s)  (t))).i = (HasPlus.plus (s.i)  (t.i)) := rfl

@[simp] theorem p_plus (s t : C.Slice) :
    ((HasPlus.plus (s)  (t))).p = (HasPlus.plus (s.p)  (t.p)) := rfl

theorem whole_plus (X Y : C.Ob) : ((HasPlus.plus (X)  (Y))).whole = (HasPlus.plus (X.whole)  (Y.whole)) := by
  apply Slice.ext <;> simp

namespace Valid

variable (hs : s.Valid) (ht : t.Valid)
include hs ht

theorem plus : ((HasPlus.plus (s)  (t))).Valid :=
  ⟨hs.i.plus ht.i, hs.p.plus ht.p, hs.mono.plus ht.mono, hs.epi.plus ht.epi⟩

theorem pull_box (U V : C.Cut) :
    ((HasPlus.plus (s)  (t))).pull (s.obj.box t.obj U V) =
      s.host.box t.host (s.pull U) (t.pull V) := by
  rw [pull,p_plus,hs.p.comap_plus_box ht.p,i_plus,hs.i.map_plus_box ht.i]
  rfl

theorem push_box (U V : C.Cut) :
    ((HasPlus.plus (s)  (t))).push (s.host.box t.host U V) =
      s.obj.box t.obj (s.push U) (t.push V) := by
  rw [push,i_plus,hs.i.comap_plus_box ht.i,p_plus,hs.p.map_plus_box ht.p]
  rfl

theorem lo_plus : ((HasPlus.plus (s)  (t))).lo = s.host.box t.host s.lo t.lo := by
  simpa only [Ob.box_bot_bot,pull_bot] using hs.pull_box ht ⊥ ⊥

theorem hi_plus : ((HasPlus.plus (s)  (t))).hi = s.host.box t.host s.hi t.hi := by
  rw [hi,i_plus,Arr.im_plus,hs.i.tgt,ht.i.tgt]; rfl

theorem over_fst : Over ((HasPlus.plus (s)  (t))) s (s.host.fst t.host) (s.obj.fst t.obj) := by
  refine ⟨hs.plus ht, hs, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, s.mid.fst t.mid, ⟨rfl,rfl⟩, ?_,?_⟩
  · rw [i_plus,Arr.fst_plus hs.i.tgt ht.i.tgt,hs.i.src,ht.i.src]
  · rw [p_plus,Arr.fst_plus hs.p.tgt ht.p.tgt,hs.p.src,ht.p.src]

theorem over_snd : Over ((HasPlus.plus (s)  (t))) t (s.host.snd t.host) (s.obj.snd t.obj) := by
  refine ⟨hs.plus ht, ht, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, s.mid.snd t.mid, ⟨rfl,rfl⟩, ?_,?_⟩
  · rw [i_plus,Arr.snd_plus hs.i.tgt ht.i.tgt,hs.i.src,ht.i.src]
  · rw [p_plus,Arr.snd_plus hs.p.tgt ht.p.tgt,hs.p.src,ht.p.src]

theorem rel_zip {x' y' : C.El} (r : s.Rel x y) (r' : t.Rel x' y') :
    ((HasPlus.plus (s)  (t))).Rel (s.host.zip t.host x x') (s.obj.zip t.obj y y') := by
  obtain ⟨z,_,rfl,rfl⟩ := r
  obtain ⟨z',_,rfl,rfl⟩ := r'
  exact ⟨s.mid.zip t.mid z z', Ob.zip_mem ..,
    hs.i.plus_zip ht.i _ _, hs.p.plus_zip ht.p _ _⟩

theorem rel_plus_iff : ((HasPlus.plus (s)  (t))).Rel x y ↔
    ∃ a b c d, s.Rel a c ∧ t.Rel b d ∧ s.host.zip t.host a b = x ∧
      s.obj.zip t.obj c d = y := by
  constructor
  · intro r
    exact ⟨_,_,_,_,(hs.over_fst ht).rel r, (hs.over_snd ht).rel r,
      Ob.unzip ((hs.plus ht).host_mem r), Ob.unzip ((hs.plus ht).obj_mem r)⟩
  · rintro ⟨_,_,_,_,rs,rt,rfl,rfl⟩
    exact hs.rel_zip ht rs rt

theorem over_inl : Over s ((HasPlus.plus (s)  (t))) (s.host.inl t.host) (s.obj.inl t.obj) := by
  refine hs.overH (hs.plus ht) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ r => ?_
  simpa only [Ob.zip_zero_right] using hs.rel_zip ht r t.rel_zero

theorem over_inr : Over t ((HasPlus.plus (s)  (t))) (s.host.inr t.host) (s.obj.inr t.obj) := by
  refine ht.overH (hs.plus ht) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ r => ?_
  simpa only [Ob.zip_zero_left] using hs.rel_zip ht s.rel_zero r

end Valid

theorem Over.pair (l : Over s t f g) (r : Over s u f' g') :
    Over s ((HasPlus.plus (t)  (u))) (f.pair f') (g.pair g') := by
  refine l.src.overH (l.tgt.plus r.tgt) (l.arr.pair r.arr) (l.obj.pair r.obj) fun _ _ h => ?_
  rw [l.arr.pair_apply r.arr, l.obj.pair_apply r.obj]
  exact l.tgt.rel_zip r.tgt (l.rel h) (r.rel h)

theorem Over.copair (l : Over s u f g) (r : Over t u f' g') :
    Over ((HasPlus.plus (s)  (t))) u (f.copair f') (g.copair g') := by
  rw [Arr.copair, Arr.copair, l.arr.src,r.arr.src,l.obj.src,r.obj.src]
  exact (l.comp (l.src.over_fst r.src)).add (r.comp (l.src.over_snd r.src))

theorem Over.plus (l : Over s t f g) (r : Over s' t' f' g') :
    Over ((HasPlus.plus (s)  (s'))) ((HasPlus.plus (t)  (t'))) ((HasPlus.plus (f)  (f'))) ((HasPlus.plus (g)  (g'))) := by
  rw [Arr.plus_eq_pair, Arr.plus_eq_pair g, l.arr.src,r.arr.src,l.obj.src,r.obj.src]
  exact (l.comp (l.src.over_fst r.src)).pair (r.comp (l.src.over_snd r.src))

theorem Span.plus (l : Span s t f) (r : Span s' t' f') :
    Span ((HasPlus.plus (s)  (s'))) ((HasPlus.plus (t)  (t'))) ((HasPlus.plus (f)  (f'))) :=
  (l.overH.plus r.overH).span

theorem Same.plus (l : Same s t) (r : Same s' t') : Same ((HasPlus.plus (s)  (s'))) ((HasPlus.plus (t)  (t'))) := by
  have h := l.overH.plus r.overH
  rw [Arr.id_plus_id, Arr.id_plus_id] at h
  apply h.same
  rw [l.src.hi_plus r.src, l.tgt.hi_plus r.tgt,l.host,r.host,l.hi,r.hi]

theorem SubFlat.plus (l : SubFlat s t u) (r : SubFlat s' t' u') :
    SubFlat ((HasPlus.plus (s)  (s'))) ((HasPlus.plus (t)  (t'))) ((HasPlus.plus (u)  (u'))) := by
  obtain ⟨g,g₁,g₂⟩ := l.witness
  obtain ⟨h,h₁,h₂⟩ := r.witness
  apply SubFlat.of_witness (g := (HasPlus.plus (g)  (h))) (l.tot.plus r.tot) <;> rw [mid_plus,whole_plus]
  · exact g₁.plus h₁
  · exact g₂.plus h₂

theorem Flatten.plus (l : Flatten s t u) (r : Flatten s' t' u') :
    Flatten ((HasPlus.plus (s)  (s'))) ((HasPlus.plus (t)  (t'))) ((HasPlus.plus (u)  (u'))) := by
  apply (l.sub.plus r.sub).flat
  rw [l.tot.hi_plus r.tot, l.snd.hi_plus r.snd, ← l.mid, ← r.mid,
    l.fst.pull_box r.fst,l.host,r.host,l.hi,r.hi]

theorem Over.push_graph (h : Over s t f g) : ((HasPlus.plus (s)  (t))).push f.graph = g.graph := by
  have v := h.src.plus h.tgt
  apply le_antisymm
  · intro z hz
    obtain ⟨x,hx,r⟩ := v.mem_push.mp hz
    have e := (h.arr.mem_graph.mp hx).2
    have l := h.rel ((h.src.over_fst h.tgt).rel r)
    rw [e] at l
    exact h.obj.mem_graph.mpr ⟨v.obj_mem r, h.tgt.unique l ((h.src.over_snd h.tgt).rel r)⟩
  · apply Cut.le_of_zip h.obj.graph_le_full
    intro x hx y hy hz
    obtain rfl := (h.obj.zip_mem_graph hy).mp hz
    obtain ⟨a,r⟩ := h.src.exists_rel hx
    exact v.mem_push.mpr ⟨_, h.arr.mem_graph_apply a, h.src.rel_zip h.tgt r (h.rel r)⟩

theorem Over.pull_graph (h : Over s t f g) :
    ((HasPlus.plus (s)  (t))).pull g.graph = f.graph ⊓ ((HasPlus.plus (s)  (t))).hi ⊔ ((HasPlus.plus (s)  (t))).lo := by
  rw [← h.push_graph, (h.src.plus h.tgt).pull_push']

end Conjectures.Bsd.SeedC03.Sheet.Slice
end
-- Cat.Slice.Wt
section
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}

namespace Valid

theorem src_i (h : s.Valid) : s.i.src = s.mid := h.i.src
theorem tgt_i (h : s.Valid) : s.i.tgt = s.host := h.i.tgt
theorem src_p (h : s.Valid) : s.p.src = s.mid := h.p.src
theorem tgt_p (h : s.Valid) : s.p.tgt = s.obj := h.p.tgt


theorem thenDo_valid [C.Reg] (hs : s.Valid) (ht : t.Valid) (mid : s.obj = t.host) :
    (s.thenDo t).Valid := (hs.flatten ht mid).tot

end Valid


theorem span_iff :
    Span s t f ↔ s.Valid ∧ t.Valid ∧ ((Arr.On (f)  (s.host)  (t.host))) ∧
      f.map s.lo ≤ t.lo ∧ f.map s.hi ≤ t.hi := by
  constructor
  · exact fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩
  · exact fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩

theorem over_iff :
    Over s t f g ↔ (s.Valid ∧ t.Valid) ∧
      (((Arr.On (f)  (s.host)  (t.host))) ∧ ((Arr.On (g)  (s.obj)  (t.obj)))) ∧
      ∃ h : C.Arr, ((Arr.On (h)  (s.mid)  (t.mid))) ∧ (Arr.comp (f)  (s.i)) = (Arr.comp (t.i)  (h)) ∧ (Arr.comp (g)  (s.p)) = (Arr.comp (t.p)  (h)) := by
  constructor
  · exact fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b⟩,⟨c,d⟩,e⟩
  · exact fun ⟨⟨a,b⟩,⟨c,d⟩,e⟩ => ⟨a,b,c,d,e⟩

end Conjectures.Bsd.SeedC03.Sheet.Slice
end
-- Cat.Slice.Map
section
namespace Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {D : Sheet} (F : C.Map D)

namespace Map

theorem sliceDom_iff : F.SliceDom s ↔ F.Dom s.host ∧ F.Dom s.mid ∧ F.Dom s.obj := by
  constructor <;> exact fun ⟨a,b,c⟩ => ⟨a,b,c⟩

@[simp] theorem sliceDom [F.Total] (s : C.Slice) : F.SliceDom s := by (focus (rename_i auxH0; exact Iff.mpr (sliceDom_iff F) ⟨dom_all F (Slice.host s), ⟨dom_all F (Slice.mid s), dom_all F (Slice.obj s)⟩⟩))

theorem slice_whole (h : F.Dom X) : F.slice X.whole = (F.ob X).whole := by
  unfold Ob.whole slice
  simp only [F.arr_id h]

theorem over_slice_of_valid (h : s.Over t f g) (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    (F.slice s).Over (F.slice t) (F.arr f) (F.arr g) := by
  have ha := h.arr
  have hb := h.obj
  obtain ⟨r,hr,a,b⟩ := h.sq
  refine ⟨vs, vt, by exact Iff.mpr Arr.on_iff ⟨Eq.trans (Eq.trans (src_arr F f) (congrArg (fun x => F.5 x) (And.left (Iff.mp Arr.on_iff ha)))) (Eq.symm (host_slice F s)), Eq.trans (Eq.trans (tgt_arr F f) (congrArg (fun x => F.5 x) (And.right (Iff.mp Arr.on_iff ha)))) (Eq.symm (host_slice F t))⟩, by exact Iff.mpr Arr.on_iff ⟨Eq.trans (Eq.trans (src_arr F g) (congrArg (fun x => F.5 x) (And.left (Iff.mp Arr.on_iff hb)))) (Eq.symm (obj_slice F s)), Eq.trans (Eq.trans (tgt_arr F g) (congrArg (fun x => F.5 x) (And.right (Iff.mp Arr.on_iff hb)))) (Eq.symm (obj_slice F t))⟩, F.arr r, by exact Iff.mpr Arr.on_iff ⟨Eq.trans (Eq.trans (src_arr F r) (congrArg (fun x => F.5 x) (And.left (Iff.mp Arr.on_iff hr)))) (Eq.symm (mid_slice F s)), Eq.trans (Eq.trans (tgt_arr F r) (congrArg (fun x => F.5 x) (And.right (Iff.mp Arr.on_iff hr)))) (Eq.symm (mid_slice F t))⟩, ?_,?_⟩
  · (focus (rewrite [i_slice,i_slice,← arr_comp,a,arr_comp]; rotate_left; exact Eq.trans (And.right (Iff.mp Arr.on_iff hr)) (Eq.symm (Slice.Valid.src_i (And.right (And.left (Iff.mp Slice.over_iff h))))); exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp Arr.on_iff hr))) (And.left (And.right (Iff.mp (sliceDom_iff F) ds))); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp Arr.on_iff hr))) (And.left (And.right (Iff.mp (sliceDom_iff F) dt))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i (And.right (And.left (Iff.mp Slice.over_iff h))))) (And.left (Iff.mp (sliceDom_iff F) dt)); exact Eq.trans (Slice.Valid.tgt_i (And.left (And.left (Iff.mp Slice.over_iff h)))) (Eq.symm (And.left (Iff.mp Arr.on_iff ha))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_i (And.left (And.left (Iff.mp Slice.over_iff h))))) (And.left (And.right (Iff.mp (sliceDom_iff F) ds))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i (And.left (And.left (Iff.mp Slice.over_iff h))))) (And.left (Iff.mp (sliceDom_iff F) ds)); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp Arr.on_iff ha))) (And.left (Iff.mp (sliceDom_iff F) dt)); with_reducible rfl))
  · (focus (rewrite [p_slice,p_slice,← arr_comp,b,arr_comp]; rotate_left; exact Eq.trans (And.right (Iff.mp Arr.on_iff hr)) (Eq.symm (Slice.Valid.src_p (And.right (And.left (Iff.mp Slice.over_iff h))))); exact Eq.mpr (congrArg (fun x => F.1 x) (And.left (Iff.mp Arr.on_iff hr))) (And.left (And.right (Iff.mp (sliceDom_iff F) ds))); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp Arr.on_iff hr))) (And.left (And.right (Iff.mp (sliceDom_iff F) dt))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_p (And.right (And.left (Iff.mp Slice.over_iff h))))) (And.right (And.right (Iff.mp (sliceDom_iff F) dt))); exact Eq.trans (Slice.Valid.tgt_p (And.left (And.left (Iff.mp Slice.over_iff h)))) (Eq.symm (And.left (Iff.mp Arr.on_iff hb))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_p (And.left (And.left (Iff.mp Slice.over_iff h))))) (And.left (And.right (Iff.mp (sliceDom_iff F) ds))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_p (And.left (And.left (Iff.mp Slice.over_iff h))))) (And.right (And.right (Iff.mp (sliceDom_iff F) ds))); exact Eq.mpr (congrArg (fun x => F.1 x) (And.right (Iff.mp Arr.on_iff hb))) (And.right (And.right (Iff.mp (sliceDom_iff F) dt))); with_reducible rfl))

theorem same_slice_of_valid (h : s.Same t) (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    (F.slice s).Same (F.slice t) := by
  have a := F.over_slice_of_valid h.overH ds dt vs vt
  have b := F.over_slice_of_valid h.symm.overH dt ds vt vs
  rw [F.arr_id ds.host,F.arr_id ds.obj] at a
  rw [F.arr_id dt.host,F.arr_id dt.obj] at b
  exact a.same (le_antisymm a.hi b.hi)

theorem subFlat_slice_of_valid (h : s.SubFlat t u)
    (ds : F.SliceDom s) (dt : F.SliceDom t) (du : F.SliceDom u)
    (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) (vu : (F.slice u).Valid) :
    (F.slice s).SubFlat (F.slice t) (F.slice u) := by
  obtain ⟨g,l,r⟩ := h.witness
  have d : F.SliceDom u.mid.whole := ⟨du.mid,du.mid,du.mid⟩
  have v : (F.slice u.mid.whole).Valid := by rw [slice_whole F du.mid]; exact Ob.valid_whole (ob F (Slice.mid u))
  have a := F.over_slice_of_valid l d ds v vs
  have b := F.over_slice_of_valid r d dt v vt
  rw [slice_whole F du.mid] at a b
  exact Slice.SubFlat.of_witness vu a b

section
variable [F.MidExact]

theorem valid_slice (h : s.Valid) (d : F.SliceDom s) : (F.slice s).Valid :=
  ⟨F.arr_on h.i,F.arr_on h.p,F.mono_arr h.mono (by exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_i h)) (And.left (And.right (Iff.mp (sliceDom_iff F) d)))) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i h)) (And.left (Iff.mp (sliceDom_iff F) d))),
    F.epi_arr h.epi (by exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_p h)) (And.left (And.right (Iff.mp (sliceDom_iff F) d)))) (by exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_p h)) (And.right (And.right (Iff.mp (sliceDom_iff F) d))))⟩

theorem over_slice (h : s.Over t f g) (ds : F.SliceDom s) (dt : F.SliceDom t) :
    (F.slice s).Over (F.slice t) (F.arr f) (F.arr g) :=
  F.over_slice_of_valid h ds dt (by (focus (rename_i auxH0; exact valid_slice F (And.left (And.left (Iff.mp Slice.over_iff h))) (Iff.mpr (sliceDom_iff F) ⟨And.left (Iff.mp (sliceDom_iff F) ds), ⟨And.left (And.right (Iff.mp (sliceDom_iff F) ds)), And.right (And.right (Iff.mp (sliceDom_iff F) ds))⟩⟩)))) (by (focus (rename_i auxH0; exact valid_slice F (And.right (And.left (Iff.mp Slice.over_iff h))) (Iff.mpr (sliceDom_iff F) ⟨And.left (Iff.mp (sliceDom_iff F) dt), ⟨And.left (And.right (Iff.mp (sliceDom_iff F) dt)), And.right (And.right (Iff.mp (sliceDom_iff F) dt))⟩⟩))))

theorem same_slice (h : s.Same t) (ds : F.SliceDom s) (dt : F.SliceDom t) :
    (F.slice s).Same (F.slice t) :=
  F.same_slice_of_valid h ds dt (F.valid_slice h.src ds) (F.valid_slice h.tgt dt)
end

section
variable [F.PP]

theorem cut_pull (h : s.Valid) (d : F.SliceDom s) (hu : U ≤ s.obj.full) :
    F.cut (s.pull U) = (F.slice s).pull (F.cut U) := by
  (focus (rewrite [Slice.pull,Slice.pull,i_slice,p_slice,cut_map,cut_comap]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_p h)) (And.left (And.right (Iff.mp (sliceDom_iff F) d))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_p h)) (And.right (And.right (Iff.mp (sliceDom_iff F) d))); exact le_trans hu (Eq.mpr (congrArg (fun x => Ob.full (Slice.obj s) ≤ Ob.full x) (Slice.Valid.tgt_p h)) (le_refl (Ob.full (Slice.obj s)))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_i h)) (And.left (And.right (Iff.mp (sliceDom_iff F) d))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i h)) (And.left (Iff.mp (sliceDom_iff F) d)); exact le_trans (Arr.comap_le_full (Slice.p s) U) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (Slice.i s))) (Slice.Valid.src_p h)) (congrArg (fun x => Ob.full (Slice.mid s) ≤ Ob.full x) (Slice.Valid.src_i h))) (le_refl (Ob.full (Slice.mid s)))); with_reducible rfl))

theorem cut_push (h : s.Valid) (d : F.SliceDom s) (hu : U ≤ s.host.full) :
    F.cut (s.push U) = (F.slice s).push (F.cut U) := by
  (focus (rewrite [Slice.push,Slice.push,i_slice,p_slice,cut_map,cut_comap]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_i h)) (And.left (And.right (Iff.mp (sliceDom_iff F) d))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i h)) (And.left (Iff.mp (sliceDom_iff F) d)); exact le_trans hu (Eq.mpr (congrArg (fun x => Ob.full (Slice.host s) ≤ Ob.full x) (Slice.Valid.tgt_i h)) (le_refl (Ob.full (Slice.host s)))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_p h)) (And.left (And.right (Iff.mp (sliceDom_iff F) d))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_p h)) (And.right (And.right (Iff.mp (sliceDom_iff F) d))); exact le_trans (Arr.comap_le_full (Slice.i s) U) (Eq.mpr (Eq.trans (congrArg (fun x => Ob.full x ≤ Ob.full (Arr.src (Slice.p s))) (Slice.Valid.src_i h)) (congrArg (fun x => Ob.full (Slice.mid s) ≤ Ob.full x) (Slice.Valid.src_p h))) (le_refl (Ob.full (Slice.mid s)))); with_reducible rfl))

theorem cut_hi (h : s.Valid) (d : F.SliceDom s) : F.cut s.hi = (F.slice s).hi := by
  (focus (rewrite [Slice.hi,Slice.hi,i_slice,cut_im]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.src_i h)) (And.left (And.right (Iff.mp (sliceDom_iff F) d))); exact Eq.mpr (congrArg (fun x => F.1 x) (Slice.Valid.tgt_i h)) (And.left (Iff.mp (sliceDom_iff F) d)); with_reducible rfl))

theorem cut_lo (h : s.Valid) (d : F.SliceDom s) : F.cut s.lo = (F.slice s).lo := by
  rw [Slice.lo,F.cut_pull h d bot_le,cut_bot,Slice.pull_bot]

theorem flatten_slice (h : s.Flatten t u)
    (ds : F.SliceDom s) (dt : F.SliceDom t) (du : F.SliceDom u) :
    (F.slice s).Flatten (F.slice t) (F.slice u) := by
  apply (F.subFlat_slice_of_valid h.sub ds dt du (F.valid_slice h.fst ds)
    (F.valid_slice h.snd dt) (F.valid_slice h.tot du)).flat
  rw [← F.cut_hi h.snd dt, ← F.cut_hi h.tot du,h.hi,F.cut_pull h.fst ds]
  rw [h.mid]; exact h.snd.hi_le
end

end Map
namespace Slice

variable [F.Total]

theorem Valid.map [F.MidExact] (h : s.Valid) : (F.slice s).Valid := by (focus (rename_i auxH1 auxH0; exact Map.valid_slice F h (Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (host s), ⟨Map.dom_all F (mid s), Map.dom_all F (obj s)⟩⟩)))

theorem Over.map [F.MidExact] (h : Over s t f g) :
    Over (F.slice s) (F.slice t) (F.arr f) (F.arr g) :=
  F.over_slice h (by (focus (rename_i auxH1 _; exact Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (host s), ⟨Map.dom_all F (mid s), Map.dom_all F (Slice.obj s)⟩⟩))) (by (focus (rename_i auxH1 _; exact Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (host t), ⟨Map.dom_all F (mid t), Map.dom_all F (Slice.obj t)⟩⟩)))

theorem Span.map [F.MidExact] (h : Span s t f) :
    Span (F.slice s) (F.slice t) (F.arr f) :=
  (h.overH.map F).span

theorem Same.map [F.MidExact] (h : Same s t) : Same (F.slice s) (F.slice t) :=
  F.same_slice h (by (focus (rename_i auxH1 _; exact Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (Slice.host s), ⟨Map.dom_all F (mid s), Map.dom_all F (Slice.obj s)⟩⟩))) (by (focus (rename_i auxH1 _; exact Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (Slice.host t), ⟨Map.dom_all F (mid t), Map.dom_all F (Slice.obj t)⟩⟩)))

variable [F.PP]

theorem Flatten.map (h : Flatten s t u) : Flatten (F.slice s) (F.slice t) (F.slice u) :=
  F.flatten_slice h (by (focus (rename_i auxH1 _; exact Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (Slice.host s), ⟨Map.dom_all F (Slice.mid s), Map.dom_all F (Slice.obj s)⟩⟩))) (by (focus (rename_i auxH1 _; exact Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (Slice.host t), ⟨Map.dom_all F (Slice.mid t), Map.dom_all F (Slice.obj t)⟩⟩))) (by (focus (rename_i auxH1 _; exact Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (Slice.host u), ⟨Map.dom_all F (Slice.mid u), Map.dom_all F (Slice.obj u)⟩⟩)))

theorem Valid.pull_map (h : s.Valid) (hu : U ≤ s.obj.full) :
    (F.slice s).pull (F.cut U) = F.cut (s.pull U) :=
  (F.cut_pull h (by (focus (rename_i auxH1 _; exact Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (host s), ⟨Map.dom_all F (mid s), Map.dom_all F (obj s)⟩⟩))) hu).symm

theorem Valid.push_map (h : s.Valid) (hu : U ≤ s.host.full) :
    (F.slice s).push (F.cut U) = F.cut (s.push U) :=
  (F.cut_push h (by (focus (rename_i auxH1 _; exact Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (host s), ⟨Map.dom_all F (mid s), Map.dom_all F (obj s)⟩⟩))) hu).symm

theorem Valid.hi_map (h : s.Valid) : (F.slice s).hi = F.cut s.hi := (F.cut_hi h (by (focus (rename_i auxH1 _; exact Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (host s), ⟨Map.dom_all F (mid s), Map.dom_all F (obj s)⟩⟩)))).symm

theorem Valid.lo_map (h : s.Valid) : (F.slice s).lo = F.cut s.lo := (F.cut_lo h (by (focus (rename_i auxH1 _; exact Iff.mpr (Map.sliceDom_iff F) ⟨Map.dom_all F (host s), ⟨Map.dom_all F (mid s), Map.dom_all F (obj s)⟩⟩)))).symm

end Slice

namespace Map
open Slice

theorem slice_plus [F.StrictAdd] (hs : s.Valid) (ht : t.Valid)
    (ds : F.SliceDom s) (dt : F.SliceDom t) :
    F.slice ((HasPlus.plus (s)  (t))) = (HasPlus.plus (F.slice s)  (F.slice t)) := by
  refine Slice.ext (F.ob_plus ds.host dt.host) (F.ob_plus ds.mid dt.mid)
    (F.ob_plus ds.obj dt.obj) ?_ ?_
  · (focus (rewrite [i_slice,i_plus,i_plus,i_slice,i_slice,arr_plus]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_i hs)) (And.left (And.right (Iff.mp (sliceDom_iff F) ds))); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i hs)) (And.left (Iff.mp (sliceDom_iff F) ds)); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_i ht)) (And.left (And.right (Iff.mp (sliceDom_iff F) dt))); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i ht)) (And.left (Iff.mp (sliceDom_iff F) dt)); with_reducible rfl))
  · (focus (rewrite [p_slice,p_plus,p_plus,p_slice,p_slice,arr_plus]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_p hs)) (And.left (And.right (Iff.mp (sliceDom_iff F) ds))); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p hs)) (And.right (And.right (Iff.mp (sliceDom_iff F) ds))); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_p ht)) (And.left (And.right (Iff.mp (sliceDom_iff F) dt))); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p ht)) (And.right (And.right (Iff.mp (sliceDom_iff F) dt))); with_reducible rfl))

theorem over_addator (hs : s.Valid) (ht : t.Valid)
    (ds : F.SliceDom s) (dt : F.SliceDom t)
    (vst : (F.slice ((HasPlus.plus (s)  (t)))).Valid) (vs : (F.slice s).Valid) (vt : (F.slice t).Valid) :
    Over (F.slice ((HasPlus.plus (s)  (t)))) ((HasPlus.plus (F.slice s)  (F.slice t)))
      (F.addator s.host t.host) (F.addator s.obj t.obj) := by
  refine ⟨vst, vs.plus vt, by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_addator F (host s) (host t)) (Eq.symm (Eq.trans (host_slice F (HasPlus.plus s t)) (congrArg (fun x => F.5 x) (host_plus s t)))), Eq.trans (tgt_addator F (host s) (host t)) (Eq.symm (Eq.trans (host_plus (slice F s) (slice F t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (host (slice F t))) (host_slice F s)) (congrArg (fun x => HasPlus.plus (ob F (host s)) x) (host_slice F t)))))⟩, by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_addator F (obj s) (obj t)) (Eq.symm (Eq.trans (obj_slice F (HasPlus.plus s t)) (congrArg (fun x => F.5 x) (obj_plus s t)))), Eq.trans (tgt_addator F (obj s) (obj t)) (Eq.symm (Eq.trans (obj_plus (slice F s) (slice F t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (obj (slice F t))) (obj_slice F s)) (congrArg (fun x => HasPlus.plus (ob F (obj s)) x) (obj_slice F t)))))⟩, F.addator s.mid t.mid, by exact Iff.mpr Arr.on_iff ⟨Eq.trans (src_addator F (mid s) (mid t)) (Eq.symm (Eq.trans (mid_slice F (HasPlus.plus s t)) (congrArg (fun x => F.5 x) (mid_plus s t)))), Eq.trans (tgt_addator F (mid s) (mid t)) (Eq.symm (Eq.trans (mid_plus (slice F s) (slice F t)) (Eq.trans (congrArg (fun x => HasPlus.plus x (mid (slice F t))) (mid_slice F s)) (congrArg (fun x => HasPlus.plus (ob F (mid s)) x) (mid_slice F t)))))⟩, ?_,?_⟩
  · (focus (rewrite [i_slice,i_plus,i_plus,i_slice,i_slice,
      ← hs.i.tgt,← ht.i.tgt, addator_plus,hs.i.src,ht.i.src]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_i hs)) (And.left (And.right (Iff.mp (sliceDom_iff F) ds))); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i hs)) (And.left (Iff.mp (sliceDom_iff F) ds)); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_i ht)) (And.left (And.right (Iff.mp (sliceDom_iff F) dt))); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_i ht)) (And.left (Iff.mp (sliceDom_iff F) dt)); with_reducible rfl))
  · (focus (rewrite [p_slice,p_plus,p_plus,p_slice,p_slice,
      ← hs.p.tgt,← ht.p.tgt, addator_plus,hs.p.src,ht.p.src]; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_p hs)) (And.left (And.right (Iff.mp (sliceDom_iff F) ds))); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p hs)) (And.right (And.right (Iff.mp (sliceDom_iff F) ds))); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.src_p ht)) (And.left (And.right (Iff.mp (sliceDom_iff F) dt))); exact Eq.mpr (congrArg (fun x => F.1 x) (Valid.tgt_p ht)) (And.right (And.right (Iff.mp (sliceDom_iff F) dt))); with_reducible rfl))

section
variable [F.Total] [F.PP] [C.Ab] [D.Ab]

theorem slice_subSlice [F.StrictSub] (hu : U ≤ X.full) :
    F.slice (X.subSlice U) = (F.ob X).subSlice (F.cut U) := by
  have e := StrictSub.incl (F := F) X U (by (focus (rename_i auxH4 _ _ _ _; exact dom_all F X))) (by (focus (rename_i auxH4 _ auxH2 _ _; exact dom_sub F (dom_all F X) U))) hu
  have es := congrArg Arr.src e
  rw [src_arr,Ob.src_incl,Ob.src_incl] at es
  refine Slice.ext rfl es es e ?_
  (focus (rewrite [p_slice,Ob.p_subSlice,Ob.p_subSlice,arr_id,es]; rotate_left; (focus (rename_i auxH4 _ auxH2 _ _; exact dom_sub F (dom_all F X) U)); with_reducible rfl))

theorem slice_quotSlice [F.StrictQuot] (hu : U ≤ X.full) :
    F.slice (X.quotSlice U) = (F.ob X).quotSlice (F.cut U) := by
  have e := StrictQuot.proj (F := F) X U (by (focus (rename_i auxH4 _ _ _ _; exact dom_all F X))) (by (focus (rename_i auxH4 _ auxH2 _ _; exact dom_quot F (dom_all F X) U))) hu
  have et := congrArg Arr.tgt e
  rw [tgt_arr,Ob.tgt_proj,Ob.tgt_proj] at et
  exact Slice.ext rfl rfl et (F.arr_id (by (focus (rename_i auxH4 _ _ _ _; exact dom_all F X)))) e

theorem slice_slice [F.StrictSub] [F.StrictQuot] (hu : U ≤ X.full) (hv : V ≤ X.full) :
    F.slice (X.slice U V) = (F.ob X).slice (F.cut U) (F.cut V) := by
  have e := StrictSub.incl (F := F) X V (by (focus (rename_i auxH5 _ _ _ _ _; exact dom_all F X))) (by (focus (rename_i auxH5 _ auxH3 _ _ _; exact dom_sub F (dom_all F X) V))) hv
  have es := congrArg Arr.src e
  rw [src_arr,Ob.src_incl,Ob.src_incl] at es
  have e' : F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) := by
    (focus (rewrite [Ob.cls, StrictQuot.proj, es, cut_comap, e]; rotate_left; (focus (rename_i auxH5 _ auxH3 _ _ _; exact dom_all F (Arr.src (Ob.incl X V)))); (focus (rename_i auxH5 _ auxH3 _ _ _; exact dom_all F (Arr.tgt (Ob.incl X V)))); (focus (rename_i auxH3 _ _ _; exact le_trans hu (Eq.mpr (congrArg (fun x => Ob.full X ≤ Ob.full x) (Ob.tgt_incl X V)) (le_refl (Ob.full X))))); (focus (rename_i auxH5 _ auxH3 _ _ _; exact dom_sub F (dom_all F X) V)); (focus (rename_i auxH5 _ auxH3 _ _ _; exact dom_quot F (dom_sub F (dom_all F X) V) (Arr.comap (Ob.incl X V) U))); (focus (rename_i auxH3 _ _ _; exact le_trans (Arr.comap_le_full (Ob.incl X V) U) (Eq.mpr (congrArg (fun x => Ob.full x ≤ Ob.full (Ob.sub X V)) (Ob.src_incl X V)) (le_refl (Ob.full (Ob.sub X V))))))))
    rfl
  have et := congrArg Arr.tgt e'
  rw [tgt_arr,Ob.tgt_cls,Ob.tgt_cls] at et
  exact Slice.ext rfl es et e e'

end
end Map
end Conjectures.Bsd.SeedC03.Sheet
end
-- Cat.Abel.Fork
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr

open Slice
variable {C D E : Sheet}

structure Presentation (j : C.Map D) extends Slice D where
  X : C.Ob
  dom : j.Dom X
  host_eq : host = j.ob X
  valid : toSlice.Valid

namespace Presentation

variable {j : C.Map D}

def gen {X} (d : j.Dom X) : Presentation j :=
  ⟨(j.ob X).whole, X, d, rfl, valid_whole _⟩

lemma exists_obj (j : C.Map D) [j.Spans] (A : D.Ob) :
    ∃ P : Presentation j, P.obj = A := by
  obtain ⟨X,d,U,i,p,hi,mi,hp,ep⟩ := j.presents A
  let s : D.Slice := {host := j.ob X, mid := U, obj := A, i := i, p := p}
  exact ⟨⟨s, X, d, rfl, hi, hp, mi, ep⟩, rfl⟩

def Induced (P Q : Presentation j) (f : D.Arr) : Prop :=
  ∃ a, ((Arr.On (a)  (P.X)  (Q.X))) ∧ Over P.toSlice Q.toSlice (j.arr a) f

private lemma slice_fork [D.Reg] {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    {f} (hf : (Arr.On (f)  (s.obj)  (t.obj))) :
    ∃ u, Over u s (s.host.fst t.host) s.obj.id ∧ Over u t (s.host.snd t.host) f := by
  let i := s.obj.id.pair f
  have hi : (Arr.On (i)  (s.obj)  ((HasPlus.plus (s.obj)  (t.obj)))) := On.pair (on_self _) hf
  let g : D.Slice := { host := (HasPlus.plus (s.obj)  (t.obj)), obj := s.obj, mid := s.obj, i := i, p := s.obj.id }
  have hg : g.Valid := ⟨hi, on_self _, (mono_id _).pair_left f, epi_id _⟩
  have fl := (hs.plus ht).flatten hg rfl
  refine ⟨_, fl.overH hs.flatten_whole (hs.over_fst ht) ?_,
    fl.overH ht.flatten_whole (hs.over_snd ht) ?_⟩
  · refine ⟨hg, valid_whole _, on_self _, on_self _, s.obj.id, on_self _, ?_, rfl⟩
    exact (fst_comp_pair (tgt_id _) hf.tgt).trans (id_comp (tgt_id _)).symm
  · refine ⟨hg, valid_whole _, on_self _, hf, f, hf, ?_, ?_⟩
    · exact (snd_comp_pair (tgt_id _) hf.tgt hf.src.symm).trans (id_comp hf.tgt).symm
    · exact (comp_id hf.src).trans (id_comp hf.tgt).symm

lemma on_inv {r : D.Arr} {A B} (h : (Arr.On (r)  (A)  (B))) : (Arr.On (r.inv)  (B)  (A)) := by
  simp [h.src, h.tgt]

private lemma rehost {u : D.Slice} (hu : u.Valid)
    {X} (d : j.Dom X) {r} (hr : (Arr.On (r)  (j.ob X)  (u.host))) (ir : r.Iso) :
    ∃ P : Presentation j, P.X = X ∧ Over P.toSlice u r u.obj.id := by
  let v : D.Slice := {u with host := j.ob X, i := (Arr.comp (r.inv)  (u.i))}
  have k := on_inv hr
  have hv : v.Valid := ⟨k.comp hu.i, hu.p,
    ir.inv.mono.comp hu.mono (hu.i.tgt.trans k.src.symm), hu.epi⟩
  refine ⟨⟨v,X,d,rfl,hv⟩, rfl, hv, hu, hr, on_self _, u.mid.id, on_self _, ?_, ?_⟩
  · change (Arr.comp (r)  (((Arr.comp (r.inv)  (u.i))))) = (Arr.comp (u.i)  (_))
    rw [← comp_assoc, ir.comp_inv, hr.tgt, id_comp hu.i.tgt, comp_id hu.i.src]
  · exact (id_comp hu.p.tgt).trans (comp_id hu.p.src).symm

lemma fork [D.Reg] {P Q : Presentation j} {f} (hf : (Arr.On (f)  (P.obj)  (Q.obj))) :
    ∃ R : Presentation j, R.obj = P.obj ∧ R.Induced P P.obj.id ∧ R.Induced Q f := by
  obtain ⟨u,h,k⟩ := slice_fork P.valid Q.valid hf
  rw [P.host_eq, Q.host_eq] at h k
  have e : (HasPlus.plus (j.ob P.X)  (j.ob Q.X)) = u.host := h.arr.src
  have hr : (Arr.On (j.addator P.X Q.X)  (j.ob ((HasPlus.plus (P.X)  (Q.X))))  (u.host)) :=
    ⟨j.src_addator .., (j.tgt_addator ..).trans e⟩
  obtain ⟨R,eq,t⟩ := rehost h.src (j.dom_plus P.dom Q.dom) hr (j.iso_addator P.dom Q.dom)
  have h' := h.comp t
  have k' := k.comp t
  rw [j.fst_addator, comp_id h.obj.src] at h'
  rw [j.snd_addator, comp_id k.obj.src] at k'
  exact ⟨R, h'.obj.src.symm, ⟨_, ⟨eq.symm,rfl⟩, h'⟩, ⟨_, ⟨eq.symm,rfl⟩, k'⟩⟩

end Presentation

lemma over_iso {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    {f} (hf : (Arr.On (f)  (s.host)  (t.host))) (i : f.Iso)
    (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    ∃ g, Over s t f g ∧ g.Iso :=
  let h := Span.overH ⟨hs,ht,hf,lo.le,hi.le⟩
  ⟨_, h, h.iso i.mono lo hi⟩

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Abel.Natural
section
namespace Conjectures.Bsd.SeedC03.Sheet.Abel
open Ob Arr Slice

variable {C D E : Sheet} {j : C.Map D}
variable {H K : D.Map E} [H.Total] [K.Total] [H.PP] [K.PP]

lemma trans_over (η : H.Trans K) {s : D.Slice} (hs : s.Valid) :
    Over (H.slice s) (K.slice s) (η.app s.host) (η.app s.obj) := by
  refine ⟨hs.map H, hs.map K, η.on _, η.on _, η.app s.mid, η.on _, ?_, ?_⟩
  · have e := η.natural' s.i (H.dom_all _) (H.dom_all _)
    rw [hs.i.src, hs.i.tgt] at e
    exact e.symm
  · have e := η.natural' s.p (H.dom_all _) (H.dom_all _)
    rw [hs.p.src, hs.p.tgt] at e
    exact e.symm

lemma trans_ext (j : C.Map D) [j.Spans] {η θ : H.Trans K}
    (h : ∀ X, j.Dom X → η.app (j.ob X) = θ.app (j.ob X)) : η = θ := by
  have e : η.app = θ.app := by
    funext Y
    obtain ⟨P,rfl⟩ := Presentation.exists_obj j Y
    have he : η.app P.host = θ.app P.host := by rw [P.host_eq, h _ P.dom]
    exact (trans_over η P.valid).unique (he ▸ trans_over θ P.valid)
  cases η
  cases θ
  cases e
  rfl

variable {a : C.Ob → E.Arr} (h : j.GeneratorIso H K a)
include h

private lemma local_iso (P : Presentation j) :
    ∃ g, Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) g ∧ g.Iso := by
  apply over_iso (P.valid.map H) (P.valid.map K) _ (h.iso _ P.dom)
  · rw [P.valid.lo_map H, P.valid.lo_map K]
    exact h.cuts _ P.dom _ (P.host_eq ▸ P.valid.lo_le)
  · rw [P.valid.hi_map H, P.valid.hi_map K]
    exact h.cuts _ P.dom _ (P.host_eq ▸ P.valid.hi_le)
  · rw [H.host_slice, K.host_slice, P.host_eq]
    exact h.on _ P.dom

private lemma natural_induced {P Q : Presentation j} {f} (hf : P.Induced Q f) {b c}
    (hb : Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) b)
    (hc : Over (H.slice Q.toSlice) (K.slice Q.toSlice) (a Q.X) c) :
    (Arr.comp (K.arr f)  (b)) = (Arr.comp (c)  (H.arr f)) := by
  obtain ⟨u,hu,o⟩ := hf
  have e := h.natural u (hu.src ▸ P.dom) (hu.tgt ▸ Q.dom)
  rw [hu.src, hu.tgt] at e
  have lhs := (o.map K).comp hb
  rw [e] at lhs
  exact lhs.unique (hc.comp (o.map H))

private lemma natural_local [D.Reg] {P Q : Presentation j} {f} (hf : (Arr.On (f)  (P.obj)  (Q.obj)))
    {b c} (hb : Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) b)
    (hc : Over (H.slice Q.toSlice) (K.slice Q.toSlice) (a Q.X) c) :
    (Arr.comp (K.arr f)  (b)) = (Arr.comp (c)  (H.arr f)) := by
  obtain ⟨R,e,l,r⟩ := Presentation.fork hf
  obtain ⟨g,hg,_⟩ := local_iso h R
  have t : g.tgt = K.ob P.obj := hg.obj.tgt.trans (congrArg K.ob e)
  have eq := natural_induced h l hg hb
  rw [H.arr_idT, K.arr_idT, id_comp t, comp_id (show b.src = H.ob P.obj from hb.obj.src)] at eq
  exact eq ▸ natural_induced h r hg hc

lemma extend_iso [D.Reg] [j.Spans] :
    ∃ η : H.Trans K, η.IsIso ∧ ∀ X, j.Dom X → η.app (j.ob X) = a X := by
  choose P ep using Presentation.exists_obj j
  choose b hb ib using fun Y => local_iso h (P Y)
  have on (Y) : (Arr.On (b Y)  (H.ob Y)  (K.ob Y)) := by
    have e := (hb Y).obj
    rw [H.obj_slice, K.obj_slice, ep] at e
    exact e
  let η : H.Trans K := {
    dom := fun _ => K.dom_all _
    app := b
    on := on
    natural' := fun f _ _ =>
      natural_local h ⟨(ep _).symm,(ep _).symm⟩ (hb f.src) (hb f.tgt) }
  refine ⟨η, fun Y _ => ib Y, ?_⟩
  intro X d
  have ax : Over (H.slice (Presentation.gen d).toSlice) (K.slice (Presentation.gen d).toSlice)
      (a (Presentation.gen d).X) (a X) := by
    change Over (H.slice (j.ob X).whole) (K.slice (j.ob X).whole) (a X) (a X)
    rw [H.slice_whole (H.dom_all _), K.slice_whole (K.dom_all _)]
    exact over_whole (h.on _ d)
  have eq := natural_local h (f := (j.ob X).id) ⟨(ep _).symm,rfl⟩ (hb (j.ob X)) ax
  rw [K.arr_idT, H.arr_idT, id_comp (on _).tgt, comp_id (h.on _ d).src] at eq
  exact eq

end Conjectures.Bsd.SeedC03.Sheet.Abel
end
-- Cat.Slice.TensorDefs
section
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} [C.Tensor]

def mul (s t : C.Slice) : C.Slice :=
  ⟨s.host * t.host, s.mid * t.mid, s.obj * t.obj, s.i * t.i, s.p * t.p⟩

instance : Monoid C.Slice where
  mul := mul
  one := ⟨1, 1, 1, 1, 1⟩
  mul_assoc s t u := by apply Slice.ext <;> exact mul_assoc _ _ _
  one_mul s := by apply Slice.ext <;> exact one_mul _
  mul_one s := by apply Slice.ext <;> exact mul_one _

end Conjectures.Bsd.SeedC03.Sheet.Slice
end
-- Cat.Tensor.Extra
section
namespace Conjectures.Bsd.SeedC03.Sheet.Ob

variable {C : Sheet} [C.Tensor]

def Invertible (X : C.Ob) : Prop :=
  ∃ Y : C.Ob, ∃ f : C.Arr, ((Arr.On (f)  (X*Y)  (1))) ∧ f.Iso

def cross [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  U * Y.full ⊔ X.full * V

variable [C.Tag]

inductive Colors : C.Ob → Set ℝ → Prop
  | tag {s : Set ℝ} (X : C.Ob) {r : ℝ} : r ∈ s → Colors (X.tag r) s
  | one (s) : Colors 1 s
  | of_zero (h : (0 : C.Ob).Central) (s) : Colors 0 s
  | mul {X Y s} : Colors X s → Colors Y s → Colors (X*Y) s

@[simp] theorem colors_one (s : Set ℝ) : Colors (1 : C.Ob) s := .one s

@[simp] theorem colors_zero [C.Ab] [C.StrictZero] (s : Set ℝ) : Colors (0 : C.Ob) s :=
  .of_zero central_zero s

@[simp] theorem colors_tag (X : C.Ob) (r : ℝ) : (X.tag r).Colors {r} :=
  .tag _ (Set.mem_singleton _)

variable {X Y : C.Ob} {s t : Set ℝ}

theorem Colors.mono (p : X.Colors s) (h : s ⊆ t) : X.Colors t := by
  induction p with
  | tag X hr => exact .tag _ (h hr)
  | one => exact .one _
  | of_zero e => exact .of_zero e _
  | mul _ _ ihx ihy => exact .mul (ihx h) (ihy h)

theorem Colors.mul_union (p : X.Colors s) (q : Y.Colors t) :
    (X*Y).Colors (s ∪ t) :=
  .mul (p.mono Set.subset_union_left) (q.mono Set.subset_union_right)

theorem Colors.apart_tag (p : X.Colors s) (Y : C.Ob) {r : ℝ} (hr : r ∉ s) :
    X.Apart (Y.tag r) := by
  induction p with
  | tag X hr' => exact tag_apart X Y fun h => hr (h ▸ hr')
  | one => exact one_apart _
  | of_zero e => exact e _
  | mul _ _ ihx ihy => exact (ihx hr).mul_left (ihy hr)

theorem Colors.apart (p : X.Colors s) (q : Y.Colors t) (h : Disjoint s t) :
    X.Apart Y := by
  induction q with
  | tag Y hr => exact p.apart_tag Y (fun hr' => Set.disjoint_left.mp h hr' hr)
  | one => exact apart_one _
  | of_zero e => exact (e X).symm
  | mul _ _ ihx ihy => exact (ihx h).mul_right (ihy h)

theorem Colors.central (p : X.Colors ∅) : X.Central := by
  generalize hs : (∅ : Set ℝ) = s at p
  induction p with
  | tag X hr => rw [←hs] at hr; cases hr
  | one => exact central_one
  | of_zero e => exact e
  | mul _ _ ihx ihy => exact (ihx hs).mul (ihy hs)

end Conjectures.Bsd.SeedC03.Sheet.Ob
end
