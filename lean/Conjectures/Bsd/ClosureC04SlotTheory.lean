import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureStCosetService.SlotOverlap

/- Transfer the slot results of hengbote's verified ClosureStCosetService
   library to the exported C04 interface. The cross kernels agree by
   definition. In the three-band estimate, both the additive band weights
   and the two colength bounds are transported on the same intervals and
   on the same reduced object, so the pointwise hypothesis is unchanged. -/

open Conjectures.Bsd.ClosureStCosetService.LocalAux

theorem Conjectures.Bsd.ClosureC04SlotTheory : (Conjectures.Bsd.RadcomMegaC04C06.SlotTheory) := by
  refine { maxEval := ?_, upgrade := Overlap.upgrade,
           pairOverlap := Overlap.pairOverlap, threeCollision := ?_ }
  · intro W _ P F h
    have a := weakRF_maxEval h
    exact { joint_epi := a.joint_epi
            joint_mono := a.joint_mono
            eval_epi := a.eval_epi
            eval_mono := a.eval_mono }
  · intro W _ _ P F h p hp w
    intro I J K hj hk M D a b c H ha hb hc hab hD hi hj' hk' m mν wt L U col hval
    have weight : BandWeighted I m mν :=
      ⟨wt.nonneg, wt.lo, wt.hi, wt.add, wt.addν⟩
    have bounds : ObColengths ((W.place (some p)).red D (F.S M w)) L U :=
      ⟨col.le, col.anti_L, col.anti_U, col.super_L, col.sub_U⟩
    exact Overlap.threeCollision h hp w hj hk ha hb hc hab hD hi hj' hk' weight bounds hval
