import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01bArRank
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03Stage
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03bMotion
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03cPortal
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03dBundle1
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03eBundle2
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03fBundle3
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03gBundle4
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03hBundle5
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I03iWc
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.B15Sync

-- Copyright 2025 OpenAI. All rights reserved.
-- Licensed under the Apache License, Version 2.0.
-- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
-- (OAI/NumberTheory/ShaFiniteness/Bundle/Build/Specialize.lean)


/-!
# Specialization of integral maps
-/

section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}
namespace Anchor
variable {W : WC wt} (R : Anchor W) [R.Law] {A B C D E : W.Bundle}

variable {f : (Stage.Obj.Hom (A.obj) (B.obj))} {g : ∀ v, (Tower.Hom (A.loc v) (B.loc v))}
include R


variable {R}

private theorem dense (h : R.Wire A B f g) (X)
    (hi : X ⊓ f.ker = ⊥) (hm : f.map X = ⊤)
    (hd : B.deg ⊤ ≤ A.deg X) (v d) (y) (hy : y ∈ B.base v) :
    ∃ x ∈ A.base v, x ∈ A.red v X ∧ g v x - y ∈ (B.base v).down d := by
  have r := h.rebate X ⊥ {v} (fun _ => d)
  rw [Finset.sum_singleton, R.deg_bot, add_zero, Obj.Hom.comap_bot, hi,
    R.deg_bot, zero_add, hm, sup_bot_eq] at r
  let D := A.defect B.face f (h.sends v) X ⊥ d
  have e : wt v * D ≤ 0 := by
    apply WithBot.coe_le_coe.mp
    apply (WithBot.add_le_add_iff_left (R.good_top B)).mp
    rw [WithBot.coe_zero,add_zero]
    exact (add_le_add hd le_rfl).trans r
  replace e : D ≤ 0 := nonpos_of_mul_nonpos_right e (W.pos v)
  have t : B.trace v d ⊤ = ⊤ := by change (B.red v ⊤).cut (B.base v) ((B.base v).down d) = ⊤; rw [R.red_top B v]; exact Tower.Sub.cut_top _ _
  have b : B.trace v d ⊥ = ⊥ := by change (B.red v ⊥).cut (B.base v) ((B.base v).down d) = ⊥; rw [R.red_bot B v]; exact Tower.Sub.cut_bot _ _
  dsimp only [D, Contour.defect] at e
  rw [hm,sup_bot_eq,t,b,sup_bot_eq,sub_nonpos] at e
  have m := eq_of_len_eq le_top (le_antisymm (len_mono le_top) e)
  obtain ⟨z,hz,ez⟩ := Obj.Hom.mem_map.mp
    (m.ge (Cut.mem_top (x := (B.base v).cls _ ⟨y,hy⟩)))
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp hz
  have ez' : ((g v).win (h.sends v) ((h.sends v).down d)) ((A.base v).cls ((A.base v).down d) x) = (B.base v).cls ((B.base v).down d) ⟨y, hy⟩ := ez
  rw [Tower.Hom.win_cls, Lat.cls_eq_cls] at ez'
  exact ⟨x,x.property,hx,ez'⟩

variable (R)

/-- Rebate at the source projection gives surjectivity on all windows.
Lift a right inverse for the projection of the reduced graph and
compose with its target projection. -/
theorem specialize (h : A.Integral B f) (v) :
    A.Spec B f v (A.hot B f v) := by
  let G := (A.prod B).red v f.graph
  let L := G.subLat ((A.prod B).base v)
  let p := ((A.loc v).fst (B.loc v)).comp G.incl
  have hp : p.Sends L (A.base v) := fun _ hx => hx.1
  have hr : G.sub.rank = (A.loc v).rank := by
    change ((A.prod B).red v f.graph).rank = _
    exact (R.rank_red (A.prod B) v f.graph).trans ((Bundle.len_graph f).trans (R.rank_loc A v).symm)
  have hm : (A.obj.fst B.obj).map f.graph = ⊤ := by
    rw [← Bundle.graphOn_top f, Obj.Hom.fst_map_graphOn]
  have hi : f.graph ⊓ (A.obj.fst B.obj).ker = ⊥ := by
    -- rank
    have r := (A.obj.fst B.obj).rank f.graph
    rw [hm, Obj.len_top, Bundle.len_graph f, add_eq_left] at r
    exact (eq_of_len_eq bot_le (by rw [r,Cut.len_bot])).symm
  rw [Bundle.Integral, Bundle.Fee, WithBot.coe_zero, add_zero] at h
  have onto : p.Onto L (A.base v) := hp.onto (by
    intro y hy
    obtain ⟨x,hx,hxG,e⟩ := dense (R.fst A B) _ hi hm h v 1 y hy
    refine ⟨⟨x,hxG⟩,hx,?_⟩
    rw [← neg_sub]
    exact Lat.neg_mem _ e)
  obtain ⟨j,hj,_⟩ := onto.iso hr
  let i := j.inv
  have he x : p (i x) = x := by rw [← hj]; exact j.right x
  have hs : i.Sends (A.base v) L := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := onto.lift y hy
    rw [← hj, show i (j.hom x) = x from j.left x]
    exact hx
  let g := ((A.loc v).snd (B.loc v)).comp (G.incl.comp i)
  have hg : A.Spec B f v g := by
    refine ⟨R.sync_of_all ?_, fun _ hx => (hs hx).2⟩
    intro x
    rw [show (x,g x) = (i x).val from Prod.ext (he x).symm rfl]
    exact (i x).property
  rwa [hg.hot]

end Anchor
end WC

end Conjectures.Bsd.ShaAvImpossibleV1
