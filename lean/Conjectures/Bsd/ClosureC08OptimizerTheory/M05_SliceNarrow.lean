import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M02_CatCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M04_CatExtra
import Conjectures.Bsd.ClosureC08OptimizerTheory.M04b_MissingDefs

/-!
Auto-ported bundle `M05_SliceNarrow` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slice.Defs --- -/
namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet

variable (W : Coh)

 
structure Sat (s : W.C.Slice) : Prop where
  valid : s.Valid
  host : W.Bundle s.host
  obj : W.Bundle s.obj
  hi : W.Saturated s.host s.hi

 
def slice (A : W.C.Ob) (lo hi : W.G.Cut) : W.C.Slice :=
  A.slice (W.sat A lo) (W.sat A hi)

 
def cell (A : W.C.Ob) (lo hi : W.G.Cut) : W.C.Ob := (W.slice A lo hi).obj

def preSlice (A : W.C.Ob) (x : W.G.Cut) : W.C.Slice :=
  A.subSlice (W.sat A x)

def postSlice (A : W.C.Ob) (x : W.G.Cut) : W.C.Slice :=
  A.quotSlice (W.sat A x)

variable (A : W.C.Ob)

@[simp] theorem host_slice (x y : W.G.Cut) :
    (W.slice A x y).host = A := rfl

@[simp] theorem mid_slice (x y : W.G.Cut) :
    (W.slice A x y).mid = W.pre A y := rfl

@[simp] theorem obj_slice (x y : W.G.Cut) :
    (W.slice A x y).obj = W.cell A x y := rfl

@[simp] theorem i_slice (x y : W.G.Cut) :
    (W.slice A x y).i = W.inc A y := rfl

@[simp] theorem host_preSlice (x : W.G.Cut) :
    (W.preSlice A x).host = A := rfl

@[simp] theorem mid_preSlice (x : W.G.Cut) :
    (W.preSlice A x).mid = W.pre A x := rfl

@[simp] theorem obj_preSlice (x : W.G.Cut) :
    (W.preSlice A x).obj = W.pre A x := rfl

@[simp] theorem i_preSlice (x : W.G.Cut) :
    (W.preSlice A x).i = W.inc A x := rfl

@[simp] theorem p_preSlice (x : W.G.Cut) :
    (W.preSlice A x).p = (W.pre A x).id := rfl

@[simp] theorem host_postSlice (x : W.G.Cut) :
    (W.postSlice A x).host = A := rfl

@[simp] theorem mid_postSlice (x : W.G.Cut) :
    (W.postSlice A x).mid = A := rfl

@[simp] theorem obj_postSlice (x : W.G.Cut) :
    (W.postSlice A x).obj = W.post A x := rfl

@[simp] theorem i_postSlice (x : W.G.Cut) :
    (W.postSlice A x).i = A.id := rfl

@[simp] theorem p_postSlice (x : W.G.Cut) :
    (W.postSlice A x).p = W.proj A x := rfl

end Conjectures.Bsd.SeedC03.Coh

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Lattice --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}

namespace Slice

theorem pull_mono (s : C.Slice) (h : U ≤ V) : s.pull U ≤ s.pull V :=
  s.i.map_mono (s.p.comap_mono h)

theorem push_mono (s : C.Slice) (h : U ≤ V) : s.push U ≤ s.push V :=
  s.p.map_mono (s.i.comap_mono h)

@[simp] theorem pull_bot (s : C.Slice) : s.pull ⊥ = s.lo := rfl

theorem lo_le_pull (s : C.Slice) (U : C.Cut) : s.lo ≤ s.pull U := s.pull_mono bot_le

theorem pull_le_hi (s : C.Slice) (U : C.Cut) : s.pull U ≤ s.hi := s.i.map_le_im _

theorem lo_le_hi (s : C.Slice) : s.lo ≤ s.hi := s.pull_le_hi ⊥

theorem lo_eq (s : C.Slice) : s.lo = s.i.map s.p.ker := rfl

theorem hi_eq (s : C.Slice) : s.hi = s.i.im := rfl

theorem push_sup (s : C.Slice) (hV : V ≤ s.hi) (U : C.Cut) : s.push (U ⊔ V) = s.push U ⊔ s.push V := by
  rw [push, s.i.comap_sup hV, Arr.map_sup]; rfl

theorem Rel.hi (h : s.Rel x y) : x ∈ s.hi := by
  obtain ⟨_, _, rfl, _⟩ := h
  exact s.i.apply_mem_im _

theorem rel_zero (s : C.Slice) : s.Rel 0 0 :=
  ⟨0, Cut.zero_mem _, map_zero _, map_zero _⟩

theorem Rel.add {x' y' : C.El} (h : s.Rel x y) (h' : s.Rel x' y') :
    s.Rel (x + x') (y + y') := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  obtain ⟨z', hz', rfl, rfl⟩ := h'
  exact ⟨(z + z'), Cut.add_mem _ hz hz', map_add _ _ _, map_add _ _ _⟩

theorem Rel.neg (h : s.Rel x y) :
    s.Rel (-x) (-y) := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  exact ⟨(-z), Cut.neg_mem _ hz, map_neg _ _, map_neg _ _⟩

theorem Rel.sub {x' y' : C.El} (h : s.Rel x y) (h' : s.Rel x' y') :
    s.Rel (x - x') (y - y') := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  obtain ⟨z', hz', rfl, rfl⟩ := h'
  exact ⟨(z - z'), Cut.sub_mem _ hz hz', map_sub _ _ _, map_sub _ _ _⟩

theorem rel_of_mem (hz : x ∈ s.mid.full) : s.Rel (s.i x) (s.p x) :=
  ⟨x, hz, rfl, rfl⟩

namespace Valid

variable (h : s.Valid)
include h

theorem hi_le : s.hi ≤ s.host.full := by
  rw [← h.i.tgt]
  exact s.i.im_le_full

theorem lo_le : s.lo ≤ s.host.full := s.lo_le_hi.trans h.hi_le

theorem pull_le (U : C.Cut) : s.pull U ≤ s.host.full := (s.pull_le_hi _).trans h.hi_le

theorem push_le (U : C.Cut) : s.push U ≤ s.obj.full := by
  rw [← h.p.tgt]
  exact s.p.map_le_full _

theorem p_src : s.p.src = s.i.src := h.p.src.trans h.i.src.symm

theorem pull_full : s.pull s.obj.full = s.hi := by
  rw [pull, Arr.comap_full h.p.tgt, h.p_src]; rfl

theorem pull_inf_full (U : C.Cut) : s.pull (U ⊓ s.obj.full) = s.pull U := by
  rw [pull, ← h.p.tgt, Arr.comap_inf_tgt]; rfl

theorem pull_inf (U V : C.Cut) : s.pull (U ⊓ V) = s.pull U ⊓ s.pull V := by
  rw [pull, Arr.comap_inf, h.mono.map_inf]; rfl

theorem pull_sup (U V : C.Cut) : s.pull (U ⊔ V) = s.pull U ⊔ s.pull V := by
  rw [pull, h.epi.comap_sup, Arr.map_sup]; rfl

theorem push_inf_hi (U : C.Cut) : s.push (U ⊓ s.hi) = s.push U := by
  rw [push, Arr.comap_inf, hi, Arr.comap_im, ← h.p_src, Arr.map_inf_src]; rfl

theorem comap_pull (U : C.Cut) : s.i.comap (s.pull U) = s.p.comap U := by
  apply h.mono.comap_map
  rw [← h.p_src]; exact s.p.comap_le_full _

theorem comap_lo : s.i.comap s.lo = s.p.ker := h.comap_pull ⊥

theorem push_inf (hV : s.lo ≤ V) (U : C.Cut) : s.push (U ⊓ V) = s.push U ⊓ s.push V := by
  have hl : s.p.ker ≤ s.i.comap V := h.comap_lo ▸ s.i.comap_mono hV
  rw [push, Arr.comap_inf, Arr.map_inf hl]; rfl

theorem pull_push' (U : C.Cut) : s.pull (s.push U) = U ⊓ s.hi ⊔ s.lo := by
  rw [pull, push, Arr.comap_map, Arr.map_sup, h.p_src, Arr.map_inf_src, Arr.map_comap,
    inf_comm, sup_comm]; rfl

theorem pull_push (hl : s.lo ≤ U) (hu : U ≤ s.hi) : s.pull (s.push U) = U := by
  rw [h.pull_push', inf_eq_left.mpr hu, sup_eq_left.mpr hl]

theorem push_pull' (U : C.Cut) : s.push (s.pull U) = U ⊓ s.obj.full := by
  rw [push, h.comap_pull, Arr.map_comap, h.epi.im, h.p.tgt, inf_comm]

theorem push_pull (hu : U ≤ s.obj.full) : s.push (s.pull U) = U := by
  rw [h.push_pull', inf_eq_left.mpr hu]

theorem pull_le_pull_iff (hu : U ≤ s.obj.full) : s.pull U ≤ s.pull V ↔ U ≤ V := by
  refine ⟨fun hle => ?_, s.pull_mono⟩
  have H := s.push_mono hle
  rwa [h.push_pull hu, h.push_pull', le_inf_iff, and_iff_left hu] at H

theorem pull_inj (hu : U ≤ s.obj.full) (hv : V ≤ s.obj.full) :
    s.pull U = s.pull V ↔ U = V := by
  rw [le_antisymm_iff, h.pull_le_pull_iff hu, h.pull_le_pull_iff hv, ← le_antisymm_iff]

theorem push_lo : s.push s.lo = ⊥ := h.push_pull bot_le

theorem push_bot : s.push ⊥ = ⊥ :=
  bot_unique ((s.push_mono bot_le).trans h.push_lo.le)

theorem push_hi : s.push s.hi = s.obj.full := h.pull_full ▸ h.push_pull le_rfl

theorem push_full : s.push s.host.full = s.obj.full := by
  rw [← h.push_inf_hi, inf_eq_right.mpr h.hi_le, h.push_hi]

theorem push_sup_lo (U : C.Cut) : s.push (U ⊔ s.lo) = s.push U := by
  rw [s.push_sup s.lo_le_hi, h.push_lo, sup_bot_eq]

theorem push_le_iff (hu : U ≤ s.hi) : s.push U ≤ V ↔ U ≤ s.pull V := by
  rw [← h.pull_le_pull_iff (h.push_le _), h.pull_push', inf_eq_left.mpr hu, sup_le_iff,
      and_iff_left (s.lo_le_pull V)]

theorem push_eq_bot_iff (hu : U ≤ s.hi) : s.push U = ⊥ ↔ U ≤ s.lo := by
  rw [← le_bot_iff, h.push_le_iff hu, pull_bot]

theorem push_le_push_iff (hu : U ≤ s.hi) (hl : s.lo ≤ V) :
    s.push U ≤ s.push V ↔ U ≤ V := by
  rw [h.push_le_iff hu, h.pull_push',
      sup_eq_left.mpr (le_inf hl s.lo_le_hi), le_inf_iff, and_iff_left hu]

theorem push_inj (lu : s.lo ≤ U) (hu : U ≤ s.hi) (lv : s.lo ≤ V) (hv : V ≤ s.hi) :
    s.push U = s.push V ↔ U = V := by
  rw [le_antisymm_iff, h.push_le_push_iff hu lv, h.push_le_push_iff hv lu, ← le_antisymm_iff]

theorem rel (z : C.El) : s.Rel (s.i z) (s.p z) :=
  ⟨s.mid.id z, Ob.id_mem _ _, Arr.apply_id h.i.src z, Arr.apply_id h.p.src z⟩

theorem host_mem (r : s.Rel x y) : x ∈ s.host.full := h.hi_le r.hi

theorem obj_mem (r : s.Rel x y) : y ∈ s.obj.full := by
  obtain ⟨_, _, _, rfl⟩ := r
  exact h.p.apply_mem _

theorem mem_hi : x ∈ s.hi ↔ ∃ y, s.Rel x y := by
  constructor
  · rintro ⟨z, _, rfl⟩
    exact ⟨_, h.rel z⟩
  · rintro ⟨_, r⟩
    exact r.hi

theorem exists_rel (hy : y ∈ s.obj.full) : ∃ x, s.Rel x y := by
  obtain ⟨z, _, rfl⟩ := h.epi.surj (by rw [h.p.tgt]; exact hy)
  exact ⟨_, h.rel z⟩

theorem unique {z : C.El} (r : s.Rel x y) (r' : s.Rel x z) : y = z := by
  unfold Rel at *
  rw [← h.i.src] at r r'
  obtain ⟨_, ha, rfl, rfl⟩ := r
  obtain ⟨_, hb, e, rfl⟩ := r'
  rw [h.mono.inj hb ha e]

theorem mem_pull : x ∈ s.pull U ↔ ∃ y ∈ U, s.Rel x y := by
  constructor
  · rintro ⟨z, ⟨_, hU⟩, rfl⟩
    exact ⟨_, hU, h.rel _⟩
  · rintro ⟨_, hy, z, hz, rfl, rfl⟩
    exact ⟨z, ⟨by rw [h.p.src]; exact hz, hy⟩, rfl⟩

theorem mem_push : y ∈ s.push U ↔ ∃ x ∈ U, s.Rel x y := by
  constructor
  · rintro ⟨z, ⟨_, hU⟩, rfl⟩
    exact ⟨_, hU, h.rel _⟩
  · rintro ⟨_, hx, z, hz, rfl, rfl⟩
    exact ⟨z, ⟨by rw [h.i.src]; exact hz, hx⟩, rfl⟩

theorem mem_lo : x ∈ s.lo ↔ s.Rel x 0 := by
  simp only [lo, h.mem_pull, Cut.mem_bot, exists_eq_left]

theorem mem_pull_iff (r : s.Rel x y) : x ∈ s.pull U ↔ y ∈ U := by
  rw [h.mem_pull]
  refine ⟨?_, fun hy => ⟨_, hy, r⟩⟩
  rintro ⟨z, hz, r'⟩
  rwa [h.unique r r']

theorem mem_push_iff (r : s.Rel x y) (hlo : s.lo ≤ U) : y ∈ s.push U ↔ x ∈ U := by
  rw [← h.mem_pull_iff r, h.pull_push', sup_eq_left.mpr (le_inf hlo s.lo_le_hi),
    Cut.mem_inf, and_iff_left r.hi]

theorem mem_lo_iff (r : s.Rel x y) : x ∈ s.lo ↔ y = 0 := h.mem_pull_iff r

theorem sub_mem_lo_iff {x' y' : C.El} (r : s.Rel x y) (r' : s.Rel x' y') :
    x - x' ∈ s.lo ↔ y = y' := by
  rw [h.mem_lo_iff (r.sub r'), sub_eq_zero]

end Valid
end Slice

namespace Ob
open Slice

@[simp] theorem host_whole (X : C.Ob) :
    (X.whole).host = X := rfl

@[simp] theorem mid_whole (X : C.Ob) :
    (X.whole).mid = X := rfl

@[simp] theorem obj_whole (X : C.Ob) :
    (X.whole).obj = X := rfl

@[simp] theorem i_whole (X : C.Ob) :
    (X.whole).i = X.id := rfl

@[simp] theorem p_whole (X : C.Ob) :
    (X.whole).p = X.id := rfl

@[simp] theorem valid_whole (X : C.Ob) : X.whole.Valid :=
  ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, X.mono_id, X.epi_id⟩

theorem rel_whole_iff : X.whole.Rel x y ↔ x = y ∧ x ∈ X.full := by
  constructor
  · rintro ⟨_, _, rfl, rfl⟩
    exact ⟨rfl, id_mem _ _⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, id_apply hx, id_apply hx⟩

theorem pull_whole (X : C.Ob) (U : C.Cut) : X.whole.pull U = U ⊓ X.full := by
  rw [pull, i_whole, p_whole, Arr.map_comap, im_id, inf_comm]

theorem push_whole (X : C.Ob) (U : C.Cut) : X.whole.push U = U ⊓ X.full :=
  pull_whole X U

@[simp] theorem lo_whole (X : C.Ob) : X.whole.lo = ⊥ := by rw [lo, pull_whole, bot_inf_eq]

@[simp] theorem hi_whole (X : C.Ob) : X.whole.hi = X.full := im_id X

section
variable [C.Reg]

@[simp] theorem host_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).host = X := rfl

@[simp] theorem mid_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).mid = X.sub U := rfl

@[simp] theorem obj_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).obj = X.sub U := rfl

@[simp] theorem i_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).i = X.incl U := rfl

@[simp] theorem p_subSlice (X : C.Ob) (U : C.Cut) :
    (X.subSlice U).p = (X.sub U).id := rfl

@[simp] theorem valid_subSlice (X : C.Ob) (U : C.Cut) : (X.subSlice U).Valid :=
  ⟨incl_on X U, ⟨rfl,rfl⟩, mono_incl X U, epi_id (X.sub U)⟩

theorem pull_subSlice (X : C.Ob) (U V : C.Cut) :
    (X.subSlice U).pull V = (X.incl U).map V := by
  rw [pull, i_subSlice, p_subSlice, comap_id]
  exact Arr.map_inf_src _ _

theorem push_subSlice (X : C.Ob) (U V : C.Cut) :
    (X.subSlice U).push V = (X.incl U).comap V := by
  rw [push, i_subSlice, p_subSlice, map_id]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

@[simp] theorem lo_subSlice (X : C.Ob) (U : C.Cut) : (X.subSlice U).lo = ⊥ := by
  rw [lo, pull_subSlice, Arr.map_bot]

theorem hi_subSlice (h : U ≤ X.full) : (X.subSlice U).hi = U := im_incl h
end

section
variable [C.Coker]

@[simp] theorem host_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).host = X := rfl

@[simp] theorem mid_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).mid = X := rfl

@[simp] theorem obj_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).obj = X.quot U := rfl

@[simp] theorem i_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).i = X.id := rfl

@[simp] theorem p_quotSlice (X : C.Ob) (U : C.Cut) :
    (X.quotSlice U).p = X.proj U := rfl

@[simp] theorem valid_quotSlice (X : C.Ob) (U : C.Cut) : (X.quotSlice U).Valid :=
  ⟨⟨rfl,rfl⟩, proj_on X U, mono_id X, epi_proj X U⟩

theorem pull_quotSlice (X : C.Ob) (U V : C.Cut) :
    (X.quotSlice U).pull V = (X.proj U).comap V := by
  rw [pull, i_quotSlice, p_quotSlice, map_id, ← show (X.proj U).src.full = X.full by simp]
  exact inf_eq_left.mpr (Arr.comap_le_full _ _)

theorem push_quotSlice (X : C.Ob) (U V : C.Cut) :
    (X.quotSlice U).push V = (X.proj U).map V := by
  rw [push, i_quotSlice, p_quotSlice, comap_id]
  simpa only [src_proj] using Arr.map_inf_src (X.proj U) V

theorem lo_quotSlice (h : U ≤ X.full) : (X.quotSlice U).lo = U := by
  rw [lo, pull_quotSlice, Arr.comap_bot, ker_proj h]

@[simp] theorem hi_quotSlice (X : C.Ob) (U : C.Cut) : (X.quotSlice U).hi = X.full := im_id X
end

section
variable [C.Ab]

@[simp] theorem host_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).host = X := rfl

@[simp] theorem mid_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).mid = X.sub V := rfl

@[simp] theorem obj_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).obj = X.cell U V := rfl

@[simp] theorem i_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).i = X.incl V := rfl

@[simp] theorem p_slice (X : C.Ob) (U V : C.Cut) :
    (X.slice U V).p = X.cls U V := rfl

@[simp] theorem valid_slice (X : C.Ob) (U V : C.Cut) : (X.slice U V).Valid :=
  ⟨incl_on X V, ⟨src_cls X U V, tgt_cls X U V⟩, mono_incl X V, epi_cls X U V⟩

theorem lo_slice (h : U ≤ V) (hv : V ≤ X.full) : (X.slice U V).lo = U :=
  map_ker_cls h hv

theorem hi_slice (hv : V ≤ X.full) : (X.slice U V).hi = V := im_incl hv
end

end Ob
end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {f' g' : C.Arr}

theorem Span.exists_mid (h : Span s t f) :
    ∃ a, ((Arr.On (a) (s.mid) (t.mid))) ∧ (Arr.comp (f) (s.i)) = (Arr.comp (t.i) (a)) := by
  have hi : ((Arr.comp (f) (s.i))).im ≤ t.i.im := by rw [Arr.im_comp]; exact h.hi
  have ht : ((Arr.comp (f) (s.i))).tgt = t.i.tgt := h.arr.tgt.trans h.tgt.i.tgt.symm
  obtain ⟨a, ha, e⟩ := (Arr.exists_comp_eq_iff h.tgt.mono ht).mpr hi
  rw [Arr.src_comp, h.src.i.src, h.tgt.i.src] at ha
  exact ⟨a, ha, e.symm⟩

theorem Span.exists_over (h : Span s t f) : ∃ g, Over s t f g := by
  obtain ⟨a, ha, e⟩ := h.exists_mid
  have hs : ((Arr.comp (t.p) (a))).src = s.p.src := ha.src.trans h.src.p.src.symm
  have hv : a.map s.p.ker ≤ t.p.ker := by
    rw [← h.tgt.mono.map_le_map_iff, ← Arr.map_comp, ← e, Arr.map_comp]
    · exact h.lo
    rw [h.tgt.i.src, ← ha.tgt]
    exact Arr.map_le_full _ _
  have hk : s.p.ker ≤ ((Arr.comp (t.p) (a))).ker := by
    rw [Arr.ker_comp (ha.tgt.trans h.tgt.p.src.symm), ← Arr.map_le_iff_le_comap]
    · exact hv
    rw [ha.src, ← h.src.p.src]
    exact s.p.ker_le_full
  obtain ⟨g, hg, r⟩ := (Arr.exists_eq_comp_iff h.src.epi hs).mpr hk
  rw [h.src.p.tgt, Arr.tgt_comp, h.tgt.p.tgt] at hg
  exact ⟨g, h.src, h.tgt, h.arr, hg, a, ha, e, r⟩

theorem Span.over (h : Span s t f) : Over s t f (s.act t f) :=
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

private theorem span_of_rel (hs : s.Valid) (ht : t.Valid) (hf : (Arr.On (f) (s.host) (t.host)))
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

theorem Over.act (h : Over s t f g) : s.act t f = g := h.span.over.unique h

theorem Valid.over (hs : s.Valid) (ht : t.Valid) (hf : (Arr.On (f) (s.host) (t.host)))
    (hg : (Arr.On (g) (s.obj) (t.obj)))
    (h : ∀ x y, s.Rel x y → t.Rel (f x) (g y)) : Over s t f g := by
  obtain ⟨g', h'⟩ := (span_of_rel hs ht hf h).exists_over
  suffices g = g' by rwa [this]
  apply hg.ext h'.obj
  intro y hy
  obtain ⟨x, r⟩ := hs.exists_rel hy
  exact ht.unique (h _ _ r) (h'.rel r)

theorem Valid.over_id (hs : s.Valid) : Over s s s.host.id s.obj.id :=
  hs.over hs ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun x y r => by
    rwa [Ob.id_apply (hs.host_mem r), Ob.id_apply (hs.obj_mem r)]

theorem Valid.over_zero (hs : s.Valid) (ht : t.Valid) :
    Over s t (s.host.zero t.host) (s.obj.zero t.obj) :=
  hs.over ht ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ _ => t.rel_zero

theorem Over.comp (h' : Over t u f' g') (h : Over s t f g) : Over s u ((Arr.comp (f') (f))) ((Arr.comp (g') (g))) :=
  h.src.over h'.tgt (h'.arr.comp h.arr) (h'.obj.comp h.obj) fun _ _ r => h'.rel (h.rel r)

theorem Over.neg (h : Over s t f g) : Over s t (-f) (-g) :=
  h.src.over h.tgt h.arr.neg h.obj.neg fun _ _ r => (h.rel r).neg

theorem Over.add (h : Over s t f g) (h' : Over s t f' g') : Over s t (f+f') (g+g') := by
  refine h.src.over h.tgt ⟨h.arr.src,h.arr.tgt⟩ ⟨h.obj.src,h.obj.tgt⟩ fun _ _ r => ?_
  rw [Arr.add_apply (h.arr.par h'.arr), Arr.add_apply (h.obj.par h'.obj)]
  exact (h.rel r).add (h'.rel r)

theorem Over.sub (h : Over s t f g) (h' : Over s t f' g') : Over s t (f-f') (g-g') :=
  h.add h'.neg

theorem over_whole (h : (Arr.On (f) (X) (Y))) : Over X.whole Y.whole f f := by
  refine X.valid_whole.over Y.valid_whole h h fun _ _ r => ?_
  rw [Ob.rel_whole_iff] at *
  exact ⟨by rw [r.1], h.apply_mem _⟩

theorem Valid.over_mid (h : s.Valid) : Over s.mid.whole s s.i s.p := by
  refine s.mid.valid_whole.over h h.i h.p fun _ _ r => ?_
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

theorem id_comp (h' : Over u s f g') : Over u t f ((Arr.comp (g) (g'))) := by
  have e := h.comp h'
  rwa [Arr.id_comp (h'.arr.tgt.trans h.host_src.symm)] at e

end Over

theorem Over.comp_id (h : Over t u f g) (h' : Over s t X.id g') :
    Over s u f ((Arr.comp (g) (g'))) := by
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

theorem Span.comp (h' : Span t u f') (h : Span s t f) : Span s u ((Arr.comp (f') (f))) :=
  (h'.over.comp h.over).span

theorem Span.act_comp (h' : Span t u f') (h : Span s t f) :
    s.act u ((Arr.comp (f') (f))) = (Arr.comp (t.act u f') (s.act t f)) :=
  (h'.over.comp h.over).act

 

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

theorem toOver (h : Same s t) : Over s t s.host.id s.obj.id := by
  refine h.src.over h.tgt ⟨rfl,h.host⟩ ⟨rfl,h.obj⟩ fun x y r => ?_
  rwa [Ob.id_apply (h.src.host_mem r), Ob.id_apply (h.src.obj_mem r), ← h.rel]
end Same

theorem Over.replace_src (h : Over s t f g) (k : Same s u) : Over u t f g := by
  have e := h.comp_id k.symm.toOver
  rwa [Arr.comp_id (h.obj.src.trans k.obj)] at e

theorem Over.replace_tgt (h : Over s t f g) (k : Same t u) : Over s u f g := by
  have e := k.toOver.id_comp h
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
  refine h.tgt.over h.src ⟨by rw [Arr.src_inv, h.arr.tgt], by rw [Arr.tgt_inv, h.arr.src]⟩
    ⟨by rw [Arr.src_inv, h.obj.tgt], by rw [Arr.tgt_inv, h.obj.src]⟩ ?_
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

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}

namespace Valid
variable (h : s.Valid) (q : C.Charge)
include h

theorem charge_pull (hu : U ≤ s.obj.full) : q (s.pull U) = q U + q s.lo := by
  rw [pull, lo_eq, q.map_mono_arr h.mono, q.map_mono_arr h.mono, q.comap, h.epi.im,
      h.p.tgt, inf_eq_right.mpr hu]
  · rw [← h.p_src]; exact s.p.ker_le_full
  · rw [← h.p_src]; exact s.p.comap_le_full _

theorem charge_obj : q.obj s.obj = q s.hi - q s.lo := by
  rw [← h.pull_full,h.charge_pull q le_rfl,add_sub_cancel_right,q.full]

theorem charge_mid : q.obj s.mid = q s.hi := by
  rw [hi,q.im,q.arr_mono h.mono,h.i.src]

theorem charge_gap_pull (hu : U ≤ s.obj.full) (V : C.Cut) :
    q.gap (s.pull U) (s.pull V) = q.gap U V := by
  rw [Charge.gap,Charge.gap,← h.pull_inf,h.charge_pull q hu,
    h.charge_pull q (inf_le_left.trans hu), add_sub_add_right_eq_sub]

theorem charge_push (hu : U ≤ s.hi) : q (s.push U) = q.gap U s.lo := by
  rw [q.gap_eq_sup, ← inf_eq_left.mpr hu, ← h.pull_push',
    h.charge_pull q (h.push_le _), add_sub_cancel_right, inf_eq_left.mpr hu]

theorem charge_gap_push (hu : U ≤ s.hi) (V : C.Cut) :
    q.gap (s.push U) V = q.gap U (s.pull V) := by
  rw [← h.charge_gap_pull q (h.push_le _), h.pull_push', inf_eq_left.mpr hu,
    q.gap_eq_sup,q.gap_eq_sup,sup_assoc,sup_eq_right.mpr (s.lo_le_pull _)]

variable [C.Length]

theorem rk_obj : s.obj.rk = len s.hi - len s.lo :=
  h.charge_obj (Length.charge C)

theorem rk_mid : s.mid.rk = len s.hi := h.charge_mid (Length.charge C)

theorem rk_mid_le : s.mid.rk ≤ s.host.rk := h.rk_mid ▸ len_mono h.hi_le

theorem rk_obj_le : s.obj.rk ≤ s.host.rk := by
  rw [h.rk_obj]
  exact (sub_le_self _ s.lo.len_nonneg).trans (len_mono h.hi_le)

theorem len_pull (hu : U ≤ s.obj.full) : len (s.pull U) = len U + len s.lo :=
  h.charge_pull (Length.charge C) hu

theorem gap_pull (hu : U ≤ s.obj.full) (V : C.Cut) :
    gap (s.pull U) (s.pull V) = gap U V :=
  h.charge_gap_pull (Length.charge C) hu V

theorem dist_pull (hu : U ≤ s.obj.full) (hv : V ≤ s.obj.full) :
    dist (s.pull U) (s.pull V) = dist U V := by
  rw [Cut.dist_eq, Cut.dist_eq, d1,d1,h.gap_pull hu,h.gap_pull hv]

theorem len_push (hu : U ≤ s.hi) : len (s.push U) = gap U s.lo :=
  h.charge_push (Length.charge C) hu

theorem gap_push (hu : U ≤ s.hi) (V : C.Cut) :
    gap (s.push U) V = gap U (s.pull V) :=
  h.charge_gap_push (Length.charge C) hu V

end Valid
variable [C.Length]

theorem gap_pull_le (s : C.Slice) (U V : C.Cut) :
    gap (s.pull U) (s.pull V) ≤ gap U V :=
  (s.i.gap_map_le _ _).trans (s.p.gap_comap_le U V)

theorem dist_pull_le (s : C.Slice) (U V : C.Cut) :
    dist (s.pull U) (s.pull V) ≤ dist U V :=
  (s.i.dist_map_le _ _).trans (s.p.dist_comap_le U V)

theorem lipschitz_pull (s : C.Slice) : LipschitzWith 1 s.pull :=
  .of_dist_le_mul fun x y => by simpa using s.dist_pull_le x y

theorem continuous_pull (s : C.Slice) : Continuous s.pull := s.lipschitz_pull.continuous

theorem gap_push_le (s : C.Slice) (U V : C.Cut) :
    gap (s.push U) (s.push V) ≤ gap U V :=
  (s.p.gap_map_le _ _).trans (s.i.gap_comap_le U V)

theorem dist_push_le (s : C.Slice) (U V : C.Cut) :
    dist (s.push U) (s.push V) ≤ dist U V :=
  (s.p.dist_map_le _ _).trans (s.i.dist_comap_le U V)

theorem lipschitz_push (s : C.Slice) : LipschitzWith 1 s.push :=
  .of_dist_le_mul fun x y => by simpa using s.dist_push_le x y

theorem continuous_push (s : C.Slice) : Continuous s.push := s.lipschitz_push.continuous

theorem Over.len_eq (h : Over s t f g) : len g = gap (f.map s.hi) t.lo := by
  rw [← Arr.len_im,h.im,h.tgt.len_push h.span.hi]

theorem Over.len_id (h : Over s t X.id g) : len g = gap s.hi t.lo := by
  rw [h.len_eq,h.host_src,Ob.map_id,inf_eq_left.mpr h.src.hi_le]

theorem Over.src_sub_len (h : Over s t X.id g) :
    s.obj.rk - len g ≤ gap t.lo s.lo := by
  rw [h.src.rk_obj, ← gap_of_ge s.lo_le_hi,h.len_id]
  exact sub_le_iff_le_add'.mpr (gap_triangle ..)

theorem Over.tgt_sub_len (h : Over s t X.id g) :
    t.obj.rk - len g ≤ gap t.hi s.hi := by
  rw [h.tgt.rk_obj, ← gap_of_ge t.lo_le_hi,h.len_id]
  exact sub_le_iff_le_add.mpr (gap_triangle ..)

theorem Valid.rk_sub (hs : s.Valid) (ht : t.Valid) :
    s.obj.rk - t.obj.rk ≤ gap s.hi t.hi + gap t.lo s.lo := by
  rw [hs.rk_obj,ht.rk_obj,sub_sub_sub_comm]
  rw [sub_eq_add_neg,neg_sub]
  exact add_le_add (sub_le_gap _ _) (sub_le_gap _ _)

theorem Valid.dist_rk (hs : s.Valid) (ht : t.Valid) :
    dist s.obj.rk t.obj.rk ≤ dist s.hi t.hi + dist s.lo t.lo := by
  rw [hs.rk_obj,ht.rk_obj]
  rw [Real.dist_eq, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (abs_sub_le_d1 ..) (abs_sub_le_d1 ..))

end Conjectures.Bsd.SeedC03.Sheet.Slice

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Flatten --- -/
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

theorem toOver (h' : Flatten s' t' u') (l : Over s s' f g) (r : Over t t' g k) :
    Over u u' f k := by
  refine h.tot.over h'.tot (by rw [h.host,h'.host]; exact l.arr)
    (by rw [h.obj,h'.obj]; exact r.obj) ?_
  intro x z
  rw [h.rel, h'.rel]
  rintro ⟨y, h₁, h₂⟩
  exact ⟨g y, l.rel h₁, r.rel h₂⟩

theorem over_right (h' : Flatten s' t' u') (l : Over s s' f g) (tot : Over u u' f k) :
    Over t t' g k := by
  refine h.snd.over h'.snd (by rw [← h.mid, ← h'.mid]; exact l.obj)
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

theorem toOver (h : SubFlat s t u) (h' : Flatten s' t' u') (l : Over s s' f g)
    (r : Over t t' g k) : Over u u' f k := by
  refine h.tot.over h'.tot (by rw [h.host,h'.host]; exact l.arr)
    (by rw [h.obj,h'.obj]; exact r.obj) ?_
  intro _ _ hx
  obtain ⟨y, h₁, h₂⟩ := h.rel hx
  exact (h'.rel _ _).mpr ⟨g y, l.rel h₁, r.rel h₂⟩

theorem over_id (h : SubFlat s t u) (h' : Flatten s t u') :
    Over u u' u.host.id u.obj.id := by
  rw [h.host,h.obj]
  refine h.toOver h' h.fst.over_id ?_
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
    · rw [Ob.lo_whole, Arr.map_bot]; exact bot_le
    · exact (Arr.map_le_im _ _).trans (h.hi.trans (s.pull_le_hi _))
  obtain ⟨g, l⟩ := sp.exists_over
  refine ⟨g,l,u.mid.valid_whole.over h.snd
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
  have ii : (Arr.On (i) (X) (s.host)) := Ob.incl_on _ _
  have hi : i.im = s.pull t.hi := Ob.im_incl (hs.pull_le _)
  have l : Span X.whole s i := by
    refine ⟨X.valid_whole,hs,ii,by rw [Ob.lo_whole, Arr.map_bot]; exact bot_le,?_⟩
    exact (i.map_le_im _).trans (hi.le.trans (s.pull_le_hi _))
  obtain ⟨g, l⟩ := l.exists_over
  have hg : g.im = t.hi := by
    rw [l.im, Ob.hi_whole, Arr.map_full ii.src, hi, hs.push_pull]
    rw [mid]; exact ht.hi_le
  have r : Span X.whole t g :=
    ⟨X.valid_whole, ht, ⟨l.obj.src,l.obj.tgt.trans mid⟩, by rw [Ob.lo_whole, Arr.map_bot]; exact bot_le,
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
  (l.src.flatten r.src (l.obj.src.symm.trans r.arr.src)).toOver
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
    ⟨Ob.valid_whole _, hs, ⟨hu.i.src,hu.i.tgt.trans e⟩, by rw [Ob.lo_whole, Arr.map_bot]; exact bot_le,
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

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Plus --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Slice
variable {C : Sheet} {X Y Z : C.Ob} {s t u : C.Slice} {f g : C.Arr}
  {U V : C.Cut} {x y : C.El}
variable {f' g' : C.Arr} {s' t' u' : C.Slice}

@[simp] theorem host_plus (s t : C.Slice) :
    ((HasPlus.plus (s) (t))).host = (HasPlus.plus (s.host) (t.host)) := rfl

@[simp] theorem mid_plus (s t : C.Slice) :
    ((HasPlus.plus (s) (t))).mid = (HasPlus.plus (s.mid) (t.mid)) := rfl

@[simp] theorem obj_plus (s t : C.Slice) :
    ((HasPlus.plus (s) (t))).obj = (HasPlus.plus (s.obj) (t.obj)) := rfl

@[simp] theorem i_plus (s t : C.Slice) :
    ((HasPlus.plus (s) (t))).i = (HasPlus.plus (s.i) (t.i)) := rfl

@[simp] theorem p_plus (s t : C.Slice) :
    ((HasPlus.plus (s) (t))).p = (HasPlus.plus (s.p) (t.p)) := rfl

theorem whole_plus (X Y : C.Ob) : ((HasPlus.plus (X) (Y))).whole = (HasPlus.plus (X.whole) (Y.whole)) := by
  show Slice.mk (X.plus Y) (X.plus Y) (X.plus Y) (X.plus Y).id (X.plus Y).id =
    Slice.mk (X.plus Y) (X.plus Y) (X.plus Y) (X.id.plus Y.id) (X.id.plus Y.id)
  simp only [Slice.mk.injEq, true_and, and_self, ← hp_arr_eq, ← hp_ob_eq, Arr.id_plus_id]

namespace Valid

variable (hs : s.Valid) (ht : t.Valid)
include hs ht

theorem plus : ((HasPlus.plus (s) (t))).Valid :=
  ⟨hs.i.plus ht.i, hs.p.plus ht.p, hs.mono.plus ht.mono, hs.epi.plus ht.epi⟩

theorem pull_box (U V : C.Cut) :
    ((HasPlus.plus (s) (t))).pull (s.obj.box t.obj U V) =
      s.host.box t.host (s.pull U) (t.pull V) := by
  rw [pull,p_plus,hs.p.comap_plus_box ht.p,i_plus,hs.i.map_plus_box ht.i]
  rfl

theorem push_box (U V : C.Cut) :
    ((HasPlus.plus (s) (t))).push (s.host.box t.host U V) =
      s.obj.box t.obj (s.push U) (t.push V) := by
  rw [push,i_plus,hs.i.comap_plus_box ht.i,p_plus,hs.p.map_plus_box ht.p]
  rfl

theorem lo_plus : ((HasPlus.plus (s) (t))).lo = s.host.box t.host s.lo t.lo := by
  simpa only [Ob.box_bot_bot,pull_bot] using hs.pull_box ht ⊥ ⊥

theorem hi_plus : ((HasPlus.plus (s) (t))).hi = s.host.box t.host s.hi t.hi := by
  rw [hi,i_plus,hp_arr_eq,Arr.im_plus,hs.i.tgt,ht.i.tgt]; rfl

theorem over_fst : Over ((HasPlus.plus (s) (t))) s (s.host.fst t.host) (s.obj.fst t.obj) := by
  refine ⟨hs.plus ht, hs, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, s.mid.fst t.mid, ⟨rfl,rfl⟩, ?_,?_⟩
  · rw [i_plus,hp_arr_eq,Arr.fst_plus hs.i.tgt ht.i.tgt,hs.i.src,ht.i.src]
  · rw [p_plus,hp_arr_eq,Arr.fst_plus hs.p.tgt ht.p.tgt,hs.p.src,ht.p.src]

theorem over_snd : Over ((HasPlus.plus (s) (t))) t (s.host.snd t.host) (s.obj.snd t.obj) := by
  refine ⟨hs.plus ht, ht, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, s.mid.snd t.mid, ⟨rfl,rfl⟩, ?_,?_⟩
  · rw [i_plus,hp_arr_eq,Arr.snd_plus hs.i.tgt ht.i.tgt,hs.i.src,ht.i.src]
  · rw [p_plus,hp_arr_eq,Arr.snd_plus hs.p.tgt ht.p.tgt,hs.p.src,ht.p.src]

theorem rel_zip {x' y' : C.El} (r : s.Rel x y) (r' : t.Rel x' y') :
    ((HasPlus.plus (s) (t))).Rel (s.host.zip t.host x x') (s.obj.zip t.obj y y') := by
  obtain ⟨z,_,rfl,rfl⟩ := r
  obtain ⟨z',_,rfl,rfl⟩ := r'
  exact ⟨s.mid.zip t.mid z z', Ob.zip_mem ..,
    hs.i.plus_zip ht.i _ _, hs.p.plus_zip ht.p _ _⟩

theorem rel_plus_iff : ((HasPlus.plus (s) (t))).Rel x y ↔
    ∃ a b c d, s.Rel a c ∧ t.Rel b d ∧ s.host.zip t.host a b = x ∧
      s.obj.zip t.obj c d = y := by
  constructor
  · intro r
    exact ⟨_,_,_,_,(hs.over_fst ht).rel r, (hs.over_snd ht).rel r,
      Ob.unzip _ ((hs.plus ht).host_mem r), Ob.unzip _ ((hs.plus ht).obj_mem r)⟩
  · rintro ⟨_,_,_,_,rs,rt,rfl,rfl⟩
    exact hs.rel_zip ht rs rt

theorem over_inl : Over s ((HasPlus.plus (s) (t))) (s.host.inl t.host) (s.obj.inl t.obj) := by
  refine hs.over (hs.plus ht) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ r => ?_
  simpa only [Ob.zip_zero_right] using hs.rel_zip ht r t.rel_zero

theorem over_inr : Over t ((HasPlus.plus (s) (t))) (s.host.inr t.host) (s.obj.inr t.obj) := by
  refine ht.over (hs.plus ht) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ fun _ _ r => ?_
  simpa only [Ob.zip_zero_left] using hs.rel_zip ht s.rel_zero r

end Valid

theorem Over.pair (l : Over s t f g) (r : Over s u f' g') :
    Over s ((HasPlus.plus (t) (u))) (f.pair f') (g.pair g') := by
  refine l.src.over (l.tgt.plus r.tgt) (l.arr.pair r.arr) (l.obj.pair r.obj) fun _ _ h => ?_
  rw [l.arr.pair_apply r.arr, l.obj.pair_apply r.obj]
  exact l.tgt.rel_zip r.tgt (l.rel h) (r.rel h)

theorem Over.copair (l : Over s u f g) (r : Over t u f' g') :
    Over ((HasPlus.plus (s) (t))) u (f.copair f') (g.copair g') := by
  rw [Arr.copair, Arr.copair, l.arr.src,r.arr.src,l.obj.src,r.obj.src]
  exact (l.comp (l.src.over_fst r.src)).add (r.comp (l.src.over_snd r.src))

theorem Over.plus (l : Over s t f g) (r : Over s' t' f' g') :
    Over ((HasPlus.plus (s) (s'))) ((HasPlus.plus (t) (t'))) ((HasPlus.plus (f) (f'))) ((HasPlus.plus (g) (g'))) := by
  rw [Arr.plus_eq_pair, Arr.plus_eq_pair g, l.arr.src,r.arr.src,l.obj.src,r.obj.src]
  exact (l.comp (l.src.over_fst r.src)).pair (r.comp (l.src.over_snd r.src))

theorem Span.plus (l : Span s t f) (r : Span s' t' f') :
    Span ((HasPlus.plus (s) (s'))) ((HasPlus.plus (t) (t'))) ((HasPlus.plus (f) (f'))) :=
  (l.over.plus r.over).span

theorem Same.plus (l : Same s t) (r : Same s' t') : Same ((HasPlus.plus (s) (s'))) ((HasPlus.plus (t) (t'))) := by
  have h := l.toOver.plus r.toOver
  rw [Arr.id_plus_id, Arr.id_plus_id] at h
  apply h.same
  rw [l.src.hi_plus r.src, l.tgt.hi_plus r.tgt,l.host,r.host,l.hi,r.hi]

theorem SubFlat.plus (l : SubFlat s t u) (r : SubFlat s' t' u') :
    SubFlat ((HasPlus.plus (s) (s'))) ((HasPlus.plus (t) (t'))) ((HasPlus.plus (u) (u'))) := by
  obtain ⟨g,g₁,g₂⟩ := l.witness
  obtain ⟨h,h₁,h₂⟩ := r.witness
  apply SubFlat.of_witness (g := (HasPlus.plus (g) (h))) (l.tot.plus r.tot) <;> rw [mid_plus,whole_plus]
  · exact g₁.plus h₁
  · exact g₂.plus h₂

theorem Flatten.plus (l : Flatten s t u) (r : Flatten s' t' u') :
    Flatten ((HasPlus.plus (s) (s'))) ((HasPlus.plus (t) (t'))) ((HasPlus.plus (u) (u'))) := by
  apply (l.sub.plus r.sub).flat
  rw [l.tot.hi_plus r.tot, l.snd.hi_plus r.snd, ← l.mid, ← r.mid,
    l.fst.pull_box r.fst,l.host,r.host,l.hi,r.hi]

theorem Over.push_graph (h : Over s t f g) : ((HasPlus.plus (s) (t))).push f.graph = g.graph := by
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
    ((HasPlus.plus (s) (t))).pull g.graph = f.graph ⊓ ((HasPlus.plus (s) (t))).hi ⊔ ((HasPlus.plus (s) (t))).lo := by
  rw [← h.push_graph, (h.src.plus h.tgt).pull_push']

end Conjectures.Bsd.SeedC03.Sheet.Slice

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Narrow --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut

variable {C : Sheet} [C.Ab]

class Wide (P : C.Ob → Prop) : Prop where
  zero : P 0
  plus {X Y} : P X → P Y → P ((HasPlus.plus (X) (Y)))
  kernel (f : C.Arr) : P f.src → P f.tgt → P (f.src.sub f.ker)
  cokernel (f : C.Arr) : P f.src → P f.tgt → P (f.tgt.quot f.im)

 
structure Cut.Narrow (P : C.Ob → Prop) (U : C.Cut) : Prop where
  out (X : C.Ob) : ¬ P X → U ⊓ X.full = ⊥
  sub {X} : P X → P (X.sub U)

variable {P : C.Ob → Prop} [Wide P]
  {X Y : C.Ob} {U V : C.Cut}

private theorem incl_tgt (X : C.Ob) (U) : (X.incl U).tgt = X := Reg.incl_tgt ..
private theorem proj_src (X : C.Ob) (U) : (X.proj U).src = X := Coker.proj_src ..
private theorem incl_im (X : C.Ob) (U) : (X.incl U).im = U ⊓ X.full := Reg.incl_im ..
private theorem proj_ker (X : C.Ob) (U) : (X.proj U).ker = U ⊓ X.full := Coker.proj_ker ..

private theorem incl_restrict (X : C.Ob) (U) : X.incl (U ⊓ X.full) = X.incl U := by
  unfold Ob.incl
  congr 1
  exact inf_of_le_left inf_le_right

private theorem proj_restrict (X : C.Ob) (U) : X.proj (U ⊓ X.full) = X.proj U := by
  unfold Ob.proj
  congr 1
  exact inf_of_le_left inf_le_right

theorem Wide.sub_iff_quot (p : P X) : P (X.sub U) ↔ P (X.quot U) := by
  constructor <;> intro h
  · have := Wide.cokernel (X.incl U) h (by rwa [incl_tgt])
    rwa [incl_tgt, incl_im, quot, proj_restrict] at this
  · have := Wide.kernel (X.proj U) (by rwa [proj_src]) h
    rwa [proj_src, proj_ker, Ob.sub, incl_restrict] at this

namespace Cut

theorem Narrow.quot (h : U.Narrow P) (p : P X) : P (X.quot U) :=
  (Wide.sub_iff_quot p).mp (h.sub p)

private theorem sub_bot (p : P X) : P (X.sub ⊥) := by
  simpa [Ob.ker_id] using Wide.kernel X.id p p

theorem narrow_bot : (⊥ : C.Cut).Narrow P where
  out _ _ := bot_inf_eq _
  sub := sub_bot

private theorem sub_restrict (X : C.Ob) (U) : X.sub (U ⊓ X.full) = X.sub U :=
  congrArg Arr.src (incl_restrict X U)

theorem narrow_iff (p : P X) (hu : U ≤ X.full) : U.Narrow P ↔ P (X.sub U) := by
  refine ⟨fun h => h.sub p, fun h => ⟨?_, ?_⟩⟩
  · exact fun Y hn => inf_full_ne hu (by rintro rfl; contradiction)
  · intro Y q
    by_cases e : X = Y
    · subst Y; exact h
    · rw [← sub_restrict, inf_full_ne hu e]
      exact sub_bot q

theorem narrow_full (p : P X) : X.full.Narrow P :=
  (narrow_iff p le_rfl).mpr (by simpa [Ob.ker_zero] using Wide.kernel (X.zero X) p p)

theorem narrow_im (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : f.im.Narrow P := by
  rw [narrow_iff pt f.im_le_full, Wide.sub_iff_quot pt]
  exact Wide.cokernel _ ps pt

theorem narrow_ker (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : f.ker.Narrow P :=
  (narrow_iff ps f.ker_le_full).mpr (Wide.kernel _ ps pt)

namespace Narrow

theorem map (h : U.Narrow P) (f : C.Arr) (ps : P f.src) (pt : P f.tgt) :
    (f.map U).Narrow P := by
  have := narrow_im ((Arr.comp (f) (f.src.incl U))) (h.sub ps) pt
  rwa [im_comp, incl_im, map_inf_src] at this

theorem comap (h : U.Narrow P) (f : C.Arr) (ps : P f.src) (pt : P f.tgt) :
    (f.comap U).Narrow P := by
  have := narrow_ker ((Arr.comp (f.tgt.proj U) (f))) ps (h.quot pt)
  rwa [ker_comp (proj_src _ _).symm, proj_ker, comap_inf_tgt] at this

theorem inf (h : U.Narrow P) (k : V.Narrow P) : (U ⊓ V).Narrow P where
  out X hn := by rw [inf_right_comm, h.out _ hn, bot_inf_eq]
  sub {X} p := by
    have ps : P (X.incl U).src := h.sub p
    have pt : P (X.incl U).tgt := by rwa [incl_tgt]
    have := ((k.comap _ ps pt).map _ ps pt).sub p
    rwa [map_comap, incl_im, inf_right_comm, sub_restrict] at this

theorem sup (h : U.Narrow P) (k : V.Narrow P) : (U ⊔ V).Narrow P where
  out X hn := by rw [sup_inf_full_distrib, h.out _ hn, k.out _ hn, sup_idem]
  sub {X} p := by
    have ps : P (X.proj U).src := by rwa [proj_src]
    have pt : P (X.proj U).tgt := h.quot p
    have := ((k.map _ ps pt).comap _ ps pt).sub p
    rwa [comap_map, proj_src, proj_ker, ← sup_inf_full_distrib, sub_restrict] at this

omit [Wide P] in
theorem finite (h : U.Narrow P) :
    ∃ s : Finset (Subtype P), ∀ x ∈ U, ∑ X ∈ s, C.pr X.val x = x := by
  classical
  obtain ⟨s, hs⟩ := C.adm_finite U.adm
  refine ⟨s.subtype P, fun x hx => ?_⟩
  rw [Finset.sum_subtype_eq_sum_filter (fun X => C.pr X x), Finset.sum_filter_of_ne, hs x hx]
  intro X _ ne
  by_contra hn
  exact ne <| mem_bot.mp <| (h.out X hn).le (mem_inf.mpr ⟨X.id_mem_of_mem hx, X.id_mem x⟩)

end Narrow
end Cut

 
def narrow (C : Sheet) [C.Ab] (P : C.Ob → Prop) [Wide P] : Sheet where
  Ob := Subtype P
  El := C.El
  adm U := ∃ h : C.adm U, Cut.Narrow P ⟨U, h⟩
  fiber X := C.fiber X.val
  pr X := C.pr X.val
  arrows X Y := C.arrows X.val Y.val
  zero := ⟨0, Wide.zero⟩
  plus X Y := ⟨(HasPlus.plus (X.val) (Y.val)), Wide.plus X.property Y.property⟩
  fst X Y := C.fst X.val Y.val
  snd X Y := C.snd X.val Y.val
  inl X Y := C.inl X.val Y.val
  inr X Y := C.inr X.val Y.val
  adm_bot := ⟨C.adm_bot, narrow_bot⟩
  adm_inf := by
    rintro U V ⟨a, h⟩ ⟨b, k⟩
    have hh := h.inf k
    exact ⟨C.adm_inf a b, hh⟩
  adm_sup := by
    rintro U V ⟨a, h⟩ ⟨b, k⟩
    have hh := h.sup k
    exact ⟨C.adm_sup a b, hh⟩
  adm_fiber X := ⟨C.adm_fiber _, narrow_full X.property⟩
  pr_mem X := C.pr_mem _
  pr_self X := C.pr_self _
  pr_ne h := C.pr_ne (fun e => h <| Subtype.ext e)
  adm_closed hu X := C.adm_closed hu.choose _
  adm_finite hu := hu.choose_spec.finite
  src_rule := C.src_rule
  tgt_rule := C.tgt_rule
  adm_map := by
    rintro X Y f U hf ⟨a, h⟩
    have hh := h.map ⟨_, _, _, hf⟩ X.property Y.property
    exact ⟨C.adm_map hf a, hh⟩
  adm_comap := by
    rintro X Y f V hf ⟨a, h⟩
    have hh := h.comap ⟨_, _, _, hf⟩ X.property Y.property
    exact ⟨C.adm_comap hf a, hh⟩
  id_rule _ := C.id_rule _
  comp_rule := C.comp_rule
  fiber_zero := C.fiber_zero
  fst_rule _ _ := C.fst_rule ..
  snd_rule _ _ := C.snd_rule ..
  inl_rule _ _ := C.inl_rule ..
  inr_rule _ _ := C.inr_rule ..
  fst_pair _ _ := C.fst_pair _ _
  snd_pair _ _ := C.snd_pair _ _
  pair_fst_snd _ _ := C.pair_fst_snd _ _
  graph_rule X Y f s t h := C.graph_rule _ _ f s t h.choose

def Ob.widen (X : ((C.narrow P)).Ob) : C.Ob := X.1
def Arr.widen (f : ((C.narrow P)).Arr) : C.Arr := ⟨f.src.widen, f.tgt.widen, f.run, f.good⟩
def Cut.widen (U : ((C.narrow P)).Cut) : C.Cut := ⟨U.sg, U.adm.choose⟩

def Ob.narrow (X : C.Ob) (p : P X) : ((C.narrow P)).Ob := ⟨X, p⟩
def Arr.narrow (f : C.Arr) (ps : P f.src) (pt : P f.tgt) : ((C.narrow P)).Arr :=
  ⟨f.src.narrow ps, f.tgt.narrow pt, f.run, f.good⟩
def Cut.narrow (U : C.Cut) (h : U.Narrow P) : ((C.narrow P)).Cut := ⟨U.sg, ⟨U.adm, h⟩⟩

theorem Ob.widen_property (X : ((C.narrow P)).Ob) : P X.widen := X.2
theorem Cut.widen_property (U : ((C.narrow P)).Cut) : U.widen.Narrow P := U.adm.choose_spec

@[simp] theorem Ob.widen_zero : (0 : ((C.narrow P)).Ob).widen = 0 := rfl
@[simp] theorem Ob.widen_plus (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) : ((HasPlus.plus (X) (Y))).widen = (HasPlus.plus (X.widen) (Y.widen)) := rfl
@[simp] theorem Ob.widen_full (X : ((C.narrow P)).Ob) : X.full.widen = X.widen.full := rfl
@[simp] theorem Ob.widen_id (X : ((C.narrow P)).Ob) : X.id.widen = X.widen.id := rfl
@[simp] theorem Ob.widen_zero_arr (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) :
    (X.zero Y).widen = X.widen.zero Y.widen := rfl
@[simp] theorem Ob.widen_fst (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) :
    (X.fst Y).widen = X.widen.fst Y.widen := rfl
@[simp] theorem Ob.widen_snd (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) :
    (X.snd Y).widen = X.widen.snd Y.widen := rfl
@[simp] theorem Ob.widen_inl (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) :
    (X.inl Y).widen = X.widen.inl Y.widen := rfl
@[simp] theorem Ob.widen_inr (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) :
    (X.inr Y).widen = X.widen.inr Y.widen := rfl
@[simp] theorem Ob.widen_box (X : ((C.narrow P)).Ob) (Y : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) (V : ((C.narrow P)).Cut) :
    (X.box Y U V).widen = X.widen.box Y.widen U.widen V.widen := rfl
@[simp] theorem Cut.widen_bot : (⊥ : ((C.narrow P)).Cut).widen = ⊥ := rfl
@[simp] theorem Cut.widen_inf (U : ((C.narrow P)).Cut) (V : ((C.narrow P)).Cut) :
    (U ⊓ V).widen = U.widen ⊓ V.widen := rfl
@[simp] theorem Cut.widen_sup (U : ((C.narrow P)).Cut) (V : ((C.narrow P)).Cut) :
    (U ⊔ V).widen = U.widen ⊔ V.widen := rfl
@[simp] theorem Arr.widen_src (f : ((C.narrow P)).Arr) : f.src.widen = f.widen.src := rfl
@[simp] theorem Arr.widen_tgt (f : ((C.narrow P)).Arr) : f.tgt.widen = f.widen.tgt := rfl
@[simp] theorem Arr.widen_comp (g : ((C.narrow P)).Arr) (f : ((C.narrow P)).Arr) :
    ((Arr.comp (g) (f))).widen = (Arr.comp (g.widen) (f.widen)) := rfl
@[simp] theorem Arr.widen_plus (f : ((C.narrow P)).Arr) (g : ((C.narrow P)).Arr) :
    ((HasPlus.plus (f) (g))).widen = (HasPlus.plus (f.widen) (g.widen)) := rfl
@[simp] theorem Arr.widen_pair (f : ((C.narrow P)).Arr) (g : ((C.narrow P)).Arr) :
    (f.pair g).widen = f.widen.pair g.widen := rfl
@[simp] theorem Arr.widen_copair (f : ((C.narrow P)).Arr) (g : ((C.narrow P)).Arr) :
    (f.copair g).widen = f.widen.copair g.widen := rfl
@[simp] theorem Arr.widen_add (f : ((C.narrow P)).Arr) (g : ((C.narrow P)).Arr) :
    (f + g).widen = f.widen + g.widen := rfl
@[simp] theorem Arr.widen_neg (f : ((C.narrow P)).Arr) : (-f).widen = -f.widen := rfl
@[simp] theorem Arr.widen_sub (f : ((C.narrow P)).Arr) (g : ((C.narrow P)).Arr) :
    (f - g).widen = f.widen - g.widen := rfl
@[simp] theorem Arr.widen_map (f : ((C.narrow P)).Arr) (U : ((C.narrow P)).Cut) :
    (f.map U).widen = f.widen.map U.widen := rfl
@[simp] theorem Arr.widen_comap (f : ((C.narrow P)).Arr) (U : ((C.narrow P)).Cut) :
    (f.comap U).widen = f.widen.comap U.widen := rfl
@[simp] theorem Arr.widen_ker (f : ((C.narrow P)).Arr) : f.ker.widen = f.widen.ker := rfl
@[simp] theorem Arr.widen_im (f : ((C.narrow P)).Arr) : f.im.widen = f.widen.im := rfl
@[simp] theorem Arr.widen_graph (f : ((C.narrow P)).Arr) : f.graph.widen = f.widen.graph := rfl

@[simp] theorem Ob.widen_narrow (p : P X) : (X.narrow p).widen = X := rfl
@[simp] theorem Cut.widen_narrow (h : U.Narrow P) : (U.narrow h).widen = U := rfl
@[simp] theorem Arr.widen_narrow (f : C.Arr) (ps : P f.src) (pt) :
    (f.narrow ps pt).widen = f := rfl

variable {A B : (C.narrow P).Ob} {S T : (C.narrow P).Cut} {f g : (C.narrow P).Arr}

@[simp] theorem Ob.narrow_widen (p : P A.widen) : A.widen.narrow p = A := rfl
@[simp] theorem Cut.narrow_widen (h : S.widen.Narrow P) : S.widen.narrow h = S := rfl
@[simp] theorem Arr.narrow_widen (ps : P f.widen.src) (pt : P f.widen.tgt) :
    f.widen.narrow ps pt = f := rfl

theorem Ob.widen_injective : Function.Injective (Ob.widen (P := P)) :=
  Subtype.val_injective

theorem Cut.widen_injective : Function.Injective (Cut.widen (P := P)) :=
  fun _ _ h => sg_injective (congrArg (Cut.sg (C := C)) h)

theorem Arr.widen_injective : Function.Injective (Arr.widen (P := P)) :=
  fun _ _ h => Arr.ext (Ob.widen_injective (congrArg (Arr.src (C := C)) h))
    (Ob.widen_injective (congrArg (Arr.tgt (C := C)) h)) (Arr.congr_apply (C := C) h)

@[simp] theorem Ob.widen_inj : A.widen = B.widen ↔ A = B := (Ob.widen_injective (P := P)).eq_iff
@[simp] theorem Cut.widen_inj : S.widen = T.widen ↔ S = T := (Cut.widen_injective (P := P)).eq_iff
@[simp] theorem Arr.widen_inj : f.widen = g.widen ↔ f = g := (Arr.widen_injective (P := P)).eq_iff

@[simp] theorem Cut.widen_le_widen : S.widen ≤ T.widen ↔ S ≤ T := Iff.rfl
theorem Cut.mem_widen (x : C.El) : x ∈ S.widen ↔ (show ((C.narrow P)).El from x) ∈ S := Iff.rfl

theorem Arr.widen_on :
    ((Arr.On (f.widen) (A.widen) (B.widen))) ↔ ((Arr.On (f) (A) (B))) := by
  rw [on_iff, on_iff, ← widen_src, ← widen_tgt, Ob.widen_inj, Ob.widen_inj]

@[simp] theorem Arr.widen_mono : f.widen.Mono ↔ f.Mono := by
  rw [Mono, Mono, ← widen_ker, ← Cut.widen_bot (P := P), Cut.widen_inj]

@[simp] theorem Arr.widen_epi : f.widen.Epi ↔ f.Epi := by
  rw [Epi, Epi, ← widen_im, ← widen_tgt, ← widen_full, Cut.widen_inj]

@[simp] theorem Arr.widen_iso : f.widen.Iso ↔ f.Iso := and_congr widen_mono widen_epi

@[simp] theorem widen_exact : Exact f.widen g.widen ↔ Exact f g :=
  ⟨fun h => ⟨Ob.widen_injective h.mid, Cut.widen_injective h.eq⟩,
    fun h => ⟨congrArg Ob.widen h.mid, congrArg Cut.widen h.eq⟩⟩

@[simp] theorem widen_shortExact : ShortExact f.widen g.widen ↔ ShortExact f g :=
  ⟨fun h => ⟨widen_exact.mp h.toExact, widen_mono.mp h.mono, widen_epi.mp h.epi⟩,
    fun h => ⟨widen_exact.mpr h.toExact, widen_mono.mpr h.mono, widen_epi.mpr h.epi⟩⟩

theorem reg_narrow (A : ((C.narrow P)).Ob) (S : ((C.narrow P)).Cut) (h : S ≤ A.full) :
    P (Reg.incl A.widen S.widen h).src ∧ P (Reg.incl A.widen S.widen h).tgt := by
  constructor
  · have := S.widen_property.sub A.widen_property
    unfold Ob.sub Ob.incl at this
    have e : S.widen ⊓ A.widen.full = S.widen := inf_of_le_left h
    simpa only [e] using this
  · rw [Reg.incl_tgt A.widen S.widen h]
    exact A.widen_property

theorem coker_narrow (A : ((C.narrow P)).Ob) (S : ((C.narrow P)).Cut) (h : S ≤ A.full) :
    P (Coker.proj A.widen S.widen h).src ∧ P (Coker.proj A.widen S.widen h).tgt := by
  constructor
  · rw [Coker.proj_src A.widen S.widen h]
    exact A.widen_property
  · have := S.widen_property.quot A.widen_property
    unfold Ob.quot Ob.proj at this
    have e : S.widen ⊓ A.widen.full = S.widen := inf_of_le_left h
    simpa only [e] using this

instance : ((C.narrow P)).Ab where
  incl A S h := (Reg.incl A.widen S.widen h).narrow (reg_narrow A S h).1 (reg_narrow A S h).2
  incl_tgt A S h := Ob.widen_injective (Reg.incl_tgt A.widen S.widen h)
  incl_mono A S h := widen_mono.mp (Reg.incl_mono A.widen S.widen h)
  incl_im A S h := Cut.widen_injective (Reg.incl_im A.widen S.widen h)
  proj A S h :=
    (Coker.proj A.widen S.widen h).narrow (coker_narrow A S h).1 (coker_narrow A S h).2
  proj_src A S h := Ob.widen_injective (Coker.proj_src A.widen S.widen h)
  proj_epi A S h := widen_epi.mp (Coker.proj_epi A.widen S.widen h)
  proj_ker A S h := Cut.widen_injective (Coker.proj_ker A.widen S.widen h)

@[simp] theorem Ob.widen_incl (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) :
    (X.incl U).widen = X.widen.incl U.widen := rfl
@[simp] theorem Ob.widen_sub (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) :
    (X.sub U).widen = X.widen.sub U.widen := rfl
@[simp] theorem Ob.widen_proj (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) :
    (X.proj U).widen = X.widen.proj U.widen := rfl
@[simp] theorem Ob.widen_quot (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) :
    (X.quot U).widen = X.widen.quot U.widen := rfl
@[simp] theorem Ob.widen_cell (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) (V : ((C.narrow P)).Cut) :
    (X.cell U V).widen = X.widen.cell U.widen V.widen := rfl
@[simp] theorem Ob.widen_cls (X : ((C.narrow P)).Ob) (U : ((C.narrow P)).Cut) (V : ((C.narrow P)).Cut) :
    (X.cls U V).widen = X.widen.cls U.widen V.widen := rfl

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Balanced --- -/
namespace Conjectures.Bsd.SeedC03.Sheet.Charge
variable {C : Sheet}

 
structure Balanced (q : C.Charge) (A : C.Ob) : Prop where
  obj : q.obj A = 0
  le {U} : U ≤ A.full → q U ≤ 0

variable {q : C.Charge} {A B : C.Ob} {f g : C.Arr} {U : C.Cut}

theorem balanced_zero (q : C.Charge) : q.Balanced 0 :=
  ⟨q.obj_zero, fun h => by simp at h; rw [h]; exact q.zero.le⟩

namespace Balanced

theorem mono (h : q.Balanced f.tgt) (m : f.Mono) (e : q.obj f.src = 0) :
    q.Balanced f.src :=
  ⟨e, fun le => by rw [← q.map_mono_arr m le]; exact h.le (f.map_le_full _)⟩

theorem epi (h : q.Balanced f.src) (m : f.Epi) (e : q.obj f.tgt = 0) :
    q.Balanced f.tgt := by
  have p := q.arr_add_ker f
  rw [h.obj, q.arr_epi m, e, zero_add] at p
  refine ⟨e, ?_⟩
  intro U hu
  simpa [q.comap, m.im, inf_eq_right.mpr hu, p] using h.le (f.comap_le_full U)

theorem iso (h : q.Balanced f.src) (i : f.Iso) :
    q.Balanced f.tgt :=
  h.epi i.epi ((q.obj_iso i).symm.trans h.obj)

theorem ses (h : q.Balanced f.src) (k : q.Balanced g.tgt) (s : ShortExact f g) :
    q.Balanced f.tgt := by
  refine ⟨by rw [q.shortExact s, h.obj, k.obj, add_zero], ?_⟩
  intro U hu
  rw [← q.map g (s.mid ▸ hu), ← s.eq]
  refine add_nonpos (k.le (g.map_le_full U)) ?_
  rw [inf_comm, ← q.comap_mono_arr s.mono]
  exact h.le (f.comap_le_full _)

theorem plus (h : q.Balanced A) (k : q.Balanced B) :
    q.Balanced ((HasPlus.plus (A) (B))) :=
  h.ses k (Ob.shortExact_inl_snd)

theorem im_ker (h : q.Balanced f.src) (k : q.Balanced f.tgt) :
    q f.im = 0 ∧ q f.ker = 0 := by
  have p := q.arr_add_ker f
  rw [h.obj, arr] at p
  constructor <;> linarith [h.le f.ker_le_full, k.le f.im_le_full]

theorem sub_iff [C.Reg] (h : q.Balanced A) (hu : U ≤ A.full) :
    q.Balanced (A.sub U) ↔ q U = 0 :=
  ⟨fun p => (q.obj_sub A U hu).symm.trans p.obj,
    fun e => mono (by simpa) (A.mono_incl U) ((q.obj_sub A U hu).trans e)⟩

theorem quot_iff [C.Coker] (h : q.Balanced A) (hu : U ≤ A.full) :
    q.Balanced (A.quot U) ↔ q U = 0 := by
  have e : q.obj (A.quot U) = 0 ↔ q U = 0 := by rw [q.obj_quot A U hu, h.obj, sub_eq_zero, eq_comm]
  exact ⟨fun p => e.mp p.obj, fun p => epi (by simpa) (A.epi_proj U) (e.mpr p)⟩

end Balanced

instance [C.Ab] (q : C.Charge) : Wide q.Balanced where
  zero := q.balanced_zero
  plus := Balanced.plus
  kernel f h k := (h.sub_iff f.ker_le_full).mpr (h.im_ker k).2
  cokernel f h k := (k.quot_iff f.im_le_full).mpr (h.im_ker k).1

end Conjectures.Bsd.SeedC03.Sheet.Charge

end
