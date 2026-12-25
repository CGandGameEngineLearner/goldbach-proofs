import Mathlib
import Conjectures.Bsd.ClosureLowerHorizEndFixV1

theorem Conjectures.Bsd.LowerMixHorizApiV2 : (Conjectures.Bsd.LowerHorizEndFixV1.HorizApiFixedContract) := by
  constructor
  · intro W _ E hd h h1
    let v := W.place none
    have hv : hd.horiz 0 = v.line 1 := congrFun h 0
    have hline : v.line 1 = 1 := by rw [← hv]; exact h1
    have heq := congrArg W.d (hline.trans v.zero.symm)
    rw [v.d_line, v.d_line, mul_one, mul_zero] at heq
    exact (ne_of_gt v.pos heq).elim
  · intro hfix W _ E
    obtain ⟨r⟩ := hfix.realize W E
    exact ⟨r, r.horiz_zero, r.horiz_axis, r.horiz_add, r.act_one⟩
