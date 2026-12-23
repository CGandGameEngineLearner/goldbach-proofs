import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Subseq

/- Modified from openai/math, BSD/RADCOM/Cat/LocLen/SES.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Construction from the explicit exact sequences of subobjects. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core

variable {C : Sheet} [C.Ab] {i p : C.Arr} {X Y : C.Ob}
theorem mono_seq (a : i.On X Y) (m : i.Mono) : SES X Y (Y.quot i.im) := by
  have le : i.im ≤ Y.full := by rw [← a.tgt];exact i.im_le_full
  exact ⟨i,_,a,Y.proj_on _,⟨⟨a.tgt.trans (Y.src_proj _).symm,(Ob.ker_proj le).symm⟩,m,Y.epi_proj _⟩⟩

theorem epi_seq (a : p.On X Y) (e : p.Epi) : SES (X.sub p.ker) X Y := by
  have le : p.ker ≤ X.full := by rw [← a.src];exact p.ker_le_full
  exact ⟨_,p,X.incl_on _,a,⟨⟨(X.tgt_incl _).trans a.src.symm,Ob.im_incl le⟩,X.mono_incl _,e⟩⟩

variable {W : Coh} [W.Strict] {v : W.Place} [Layers v]
  {A : W.C.Ob} {U V : W.C.Cut} {L : W.C.Ob → ℝ}

def OnCuts (v : W.Place) (U : W.C.Cut) := ∀ X : W.C.Ob, v.Local (X.sub U)

theorem on_single (v : W.Place) [Layers v] (u : U ≤ A.full) :
    OnCuts v U ↔ v.Local (A.sub U) := by
  refine ⟨fun h => h A,fun h B => ?_⟩
  by_cases e : A = B
  · exact e ▸ h
  rw [← sub_inf B U,Cut.inf_full_ne u e,sub_bot]
  exact local_zero v

theorem on_comap (f : W.C.Arr) (m : f.Mono) (h : OnCuts v U) : OnCuts v (f.comap U) := by
  rw [on_single v (f.comap_le_full U)]
  let i := f.src.incl (f.comap U)
  let j := f.tgt.incl U
  have le : (f.comp i).im ≤ j.im := by
    rw [Arr.im_comp,show i.im = f.comap U from Ob.im_incl (f.comap_le_full _),
      Arr.map_comap,show j.im = U ⊓ f.tgt.full from Ob.im_incl_inf ..]
    exact le_inf inf_le_right (inf_le_left.trans f.im_le_full)
  obtain ⟨g,a,_,k,_⟩ := factor_mono (f := f.comp i) (f.tgt.mono_incl U) (f.tgt.tgt_incl U).symm le
  have mg : g.Mono := k.trans (m.comp (f.src.mono_incl _) (f.src.tgt_incl _))
  exact (mono_seq a mg).left (h _)

namespace IsState
variable (h : IsState v L)
include h

theorem sum_total {s : Finset W.C.Ob} (u : U.support ⊆ s) :
    total L U = ∑ X ∈ s, L (X.sub U) := by
  apply Finset.sum_subset u
  intro X _ hx
  rw [← sub_inf X U,Cut.not_mem_support.mp hx,sub_bot,h.zero]

theorem single_total (u : U ≤ A.full) : total L U = L (A.sub U) := by
  rw [h.sum_total (Cut.support_singleton u),Finset.sum_singleton]

theorem monotone_total (hv : OnCuts v V) (u : U ≤ V) : total L U ≤ total L V := by
  rw [h.sum_total (Cut.support_mono u)]
  apply Finset.sum_le_sum
  intro X _
  have e := h.add (proj_seq X V U) (hv X)
  rw [inf_eq_right.mpr u] at e
  exact (le_add_of_nonneg_right (h.nonneg _)).trans e.le

theorem valuation_sub (hu : v.Local (A.sub U)) (hv : v.Local (A.sub V)) :
    L (A.sub (U ⊓ V)) + L (A.sub (U ⊔ V)) = L (A.sub U) + L (A.sub V) := by
  have e := h.add (proj_seq A (U ⊔ V) V) (local_sub_sup hu hv)
  have r := h.add (proj_seq A U V) hu
  have z : (A.proj V).map V = ⊥ := by
    have m := (A.proj V).map_ker
    rw [← Arr.map_inf_src (A.proj V) V,Ob.src_proj,← Ob.ker_proj_inf]; exact m
  rw [inf_eq_right.mpr le_sup_right,Arr.map_sup,z,sup_bot_eq] at e
  linarith

theorem valuation_total (hu : OnCuts v U) (hv : OnCuts v V) :
    total L (U ⊓ V) + total L (U ⊔ V) = total L U + total L V := by
  have hl : U ≤ U ⊔ V := le_sup_left
  have hr : V ≤ U ⊔ V := le_sup_right
  rw [h.sum_total (Cut.support_mono hl),h.sum_total (Cut.support_mono hr),
    h.sum_total (Cut.support_mono (inf_le_left.trans hl)),total,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun X _ => h.valuation_sub (hu X) (hv X)

theorem mapped_total (f : W.C.Arr) (hu : OnCuts v U) (u : U ≤ f.src.full) :
    total L (f.map U) + total L (U ⊓ f.ker) = total L U := by
  rw [h.single_total u,h.single_total (inf_le_left.trans u),h.single_total (f.map_le_full _),add_comm]
  exact h.add (local_seq (Arr.on_self f) U) (hu _)

def length : W.C.LocLen where
  eval := total L
  Local := OnCuts v
  local_bot X := by rw [sub_bot]; exact local_zero v
  local_mono hv u X := local_sub_mono u (hv X)
  local_sup hu hv X := local_sub_sup (hu X) (hv X)
  local_map f U hu := (on_single v (f.map_le_full U)).mpr
    ((local_seq (Arr.on_self f) U).right (hu _))
  local_comap f _ := on_comap f
  zero := by simp [total,Cut.support_bot]
  mono := h.monotone_total
  val := h.valuation_total
  map f _ := h.mapped_total f
end IsState

theorem cut_lift (v : W.Place) [Layers v] : CutLift v where
  extend := by
    intro L h
    refine ⟨h.length,?_,fun _ => rfl,fun _ _ => h.single_total⟩
    intro X
    change OnCuts v X.full ↔ _
    rw [on_single v le_rfl,sub_full]

end EvalReduction.Core
