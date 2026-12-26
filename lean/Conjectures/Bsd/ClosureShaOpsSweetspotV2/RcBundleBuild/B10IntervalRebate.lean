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
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.B07Trace

-- Copyright 2025 OpenAI. All rights reserved.
-- Licensed under the Apache License, Version 2.0.
-- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
-- (OAI/NumberTheory/ShaFiniteness/Bundle/Build/IntervalRebate.lean)


/-!
# Rebate descends to intervals
-/

section
noncomputable section

open Filter Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}

namespace Kit
variable {K : Kit wt} {F G : K.Face}

namespace Chart
variable {A : K.Chart F} {B : K.Chart G}
variable {f : (Stage.Obj.Hom (F.obj) (G.obj))} {g : ∀ v, (Tower.Hom (F.loc v) (G.loc v))}
variable {i : (Stage.Obj.Hom (A.big.obj) (B.big.obj))} {j : ∀ v, (Tower.Hom (A.big.loc v) (B.big.loc v))}

variable [K.Law]

namespace Square
variable (h : A.Square B f g i j)
variable (v : V) (s : (g v).Sends (F.base v) (G.base v))

theorem barPre_map (t) {U U'} (le : (F.barMap G s t).map U ≤ U') :
    (A.big.barMap B.big (h.arrow.sends v) t).map (A.barPre v t U) ≤ B.barPre v t U' := by
  refine Obj.Hom.map_le.mpr fun z hz => ?_
  obtain ⟨x,hx,k,rfl⟩ := (A.mem_barPre ..).mp hz
  obtain ⟨y,e,r⟩ := h.hot v x
  have hy : y.1 ∈ B.big.base v := e ▸ h.arrow.sends v hx
  erw [barMap_atBar, B.mem_barPre]
  refine ⟨y,hy,?_,atBar_congr v t e.symm⟩
  have k' := Obj.Hom.map_le.mp le k
  rwa [barMap_atBar, atBar_congr v t (hy := (B.onto v).sends hy) r] at k'

/-- The projected pass loss cannot increase. -/
theorem defect_le (X Y t) : F.defect G f s X Y t ≤
    A.big.defect B.big i (h.arrow.sends v) (A.pre X) (B.pre Y) t := by
  rw [Contour.defect,Contour.defect,← h.pre_pass,B.trace_pre,A.trace_pre,B.trace_pre]
  rw [← add_sub_add_right_eq_sub _ _ (len (B.barPre v t ⊥)),← B.len_barPre,← B.len_barPre]
  exact sub_le_sub_left (len_mono (sup_le (h.barPre_map v s t le_sup_left)
    (B.barPre_mono _ _ le_sup_right))) _

end Square

theorem Arrow.rebate (h : A.Arrow B f g) (X Y) (s : Finset V) (t : V → ℝ) :
    A.d X + B.d Y + ↑(∑ v ∈ s, wt v * F.defect G f (h.sends v) X Y (t v)) ≤
    A.d (X ⊓ f.comap Y) + B.d (f.map X ⊔ Y) := by
  obtain ⟨i,j,r⟩ := h
  have pair (X Y) : A.d X + B.d Y =
      K.d A.label (A.pre X) + K.d B.label (B.pre Y) + (↑(-A.offset) + ↑(-B.offset)) := by
    change (K.d A.label (A.pre X) + ↑(-A.offset)) + (K.d B.label (B.pre Y) + ↑(-B.offset)) = _
    ac_rfl
  rw [pair,pair,add_right_comm,r.pre_stop,r.pre_pass]
  refine add_le_add (le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
    (r.arrow.rebate _ _ s t)) le_rfl
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (r.defect_le v _ _ _ _) (K.pos v).le

end Chart
end Kit
end WC
end Conjectures.Bsd.ShaAvImpossibleV1
