import Conjectures.TriangleLogSaving.Ol02.Quick00
import Conjectures.TriangleLogSaving.Ol02.Quick01

namespace Paired

lemma stitch {m : ℕ} (h : ((plans.drop m).take 4).all okay = true)
    (q : (plans.drop (m+4)).all okay = true) : (plans.drop m).all okay = true := by
  have e := List.take_append_drop 4 (plans.drop m)
  rw [← e,List.all_append,h,Bool.true_and,List.drop_drop]
  exact q

set_option maxRecDepth 4096 in
lemma together : allSmall := by
  change (plans.drop 0).all okay = true
  refine stitch short0 ?_
  refine stitch short4 ?_
  refine stitch short8 ?_
  refine stitch short12 ?_
  refine stitch short16 ?_
  refine stitch short20 ?_
  refine stitch short24 ?_
  refine stitch short28 ?_
  refine stitch short32 ?_
  refine stitch short36 ?_
  refine stitch short40 ?_
  refine stitch short44 ?_
  refine stitch short48 ?_
  refine stitch short52 ?_
  refine stitch short56 ?_
  refine stitch short60 ?_
  rfl
end Paired
