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
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.B14Fee
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.B15Sync

-- Copyright 2025 OpenAI. All rights reserved.
-- Licensed under the Apache License, Version 2.0.
-- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
-- (OAI/NumberTheory/ShaFiniteness/Bundle/Build/Rebate.lean)


/-!
# General rebate on an arrow with pole bound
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


/-- Local defect is at most that for projecting the restricted graph. -/
theorem defect_le_snd {v g} (q : A.Spec B f v g) (X Y d) :
    q.defect X Y d ≤ (A.prod B).defect B.face (A.obj.snd B.obj)
      ((R.snd A B).sends v) (f.graphOn X) Y d := by
  change len (B.trace v d (f.map X ⊔ Y)) - len ((q.bar d).map (A.trace v d X) ⊔ B.trace v d Y) ≤ len (B.trace v d ((A.obj.snd B.obj).map (f.graphOn X) ⊔ Y)) - len (((A.prod B).barMap B.face ((R.snd A B).sends v) d).map ((A.prod B).trace v d (f.graphOn X)) ⊔ B.trace v d Y)
  rw [f.snd_map_graphOn]
  apply sub_le_sub_left
  apply len_mono
  apply sup_le_sup_right
  apply Obj.Hom.map_le.mpr
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp ht
  obtain ⟨hx,e⟩ := (R.red_graphOn q.sync X x.val.1 x.val.2).mp hx
  exact Obj.Hom.mem_map.mpr
    ⟨(A.base v).cls _ ⟨x.val.1,x.property.1⟩,Tower.Sub.mem_cut.mpr ⟨_,hx,rfl⟩, by
      change (g.win q.sends (q.sends.down d)) ((A.base v).cls ((A.base v).down d) ⟨x.val.1, x.property.1⟩) = (((A.loc v).snd (B.loc v)).win ((R.snd A B).sends v) (((R.snd A B).sends v).down d)) (((A.prod B).base v).cls (((A.prod B).base v).down d) x)
      exact (Tower.Hom.win_cls g q.sends (q.sends.down d) ⟨x.val.1, x.property.1⟩).trans ((congrArg ((B.base v).cls ((B.base v).down d)) (Subtype.ext e)).trans (Tower.Hom.win_cls ((A.loc v).snd (B.loc v)) ((R.snd A B).sends v) (((R.snd A B).sends v).down d) x).symm)⟩

theorem rebate {k} (h : A.Fee B f k) (X Y) (s : Finset V) (z : V → ℝ)
    (hz : ∀ v ∈ s, ∃ g d, ∃ q : A.Spec B f v g, z v ≤ q.defect X Y d) :
    A.deg X + B.deg Y + ↑(∑ v ∈ s, wt v * z v) ≤
      A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k := by
  have hd v (hv : v ∈ s) : ∃ d, z v ≤ (A.prod B).defect B.face (A.obj.snd B.obj)
      ((R.snd A B).sends v) (f.graphOn X) Y d := by
    obtain ⟨g,d,q,hq⟩ := hz v hv
    exact ⟨d,hq.trans (R.defect_le_snd q X Y d)⟩
  choose! d hd using hd
  have e : f.graphOn X ⊓ (A.obj.snd B.obj).comap Y =
      f.graphOn (X ⊓ f.comap Y) := by
    apply Cut.ext; rintro ⟨x,y⟩
    change (x ∈ X ∧ f x = y) ∧ y ∈ Y ↔ (x ∈ X ∧ f x ∈ Y) ∧ f x = y
    constructor
    · rintro ⟨⟨hx,rfl⟩,hy⟩; exact ⟨⟨hx,hy⟩,rfl⟩
    · rintro ⟨⟨hx,hy⟩,rfl⟩; exact ⟨⟨hx,rfl⟩,hy⟩
  have hr := (R.snd A B).rebate (f.graphOn X) Y s d
  have hr' : (A.prod B).deg (f.graphOn X) + B.deg Y + ↑(∑ v ∈ s, wt v * (A.prod B).defect B.face (A.obj.snd B.obj) ((R.snd A B).sends v) (f.graphOn X) Y (d v)) ≤ (A.prod B).deg (f.graphOn (X ⊓ f.comap Y)) + B.deg (f.map X ⊔ Y) :=
    hr.trans_eq (congrArg₂ (· + ·) (congrArg (A.prod B).deg e) (congrArg (fun Z => B.deg (Z ⊔ Y)) (f.snd_map_graphOn X)))
  refine le_trans ?_ (add_le_add (hr'.trans (add_le_add (R.graphOn_le _) le_rfl)) le_rfl)
  rw [add_right_comm _ _ (↑k : WithBot ℝ), add_right_comm _ _ (↑k : WithBot ℝ)]
  exact add_le_add (add_le_add (attach h (R.id A) X) le_rfl)
    (WithBot.coe_le_coe.mpr (Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (hd v hv) (W.pos v).le))

end Anchor
end WC

end Conjectures.Bsd.ShaAvImpossibleV1
