import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodGenerate

namespace SelOrder.Good
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral


set_option maxHeartbeats 1000000 in
theorem good_local : GoodSpec := by
  intro K _ _ E _ M H _ _ _ m D β c hm s d h _ v hv
  letI := vnorm v
  have : ProperSpace (v.adicCompletion K) := proper v
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro ι
  have hw : wval ι D = 1 := by
    have he := (FinitePlace.norm_eq_one_iff_notMem K v (D : 𝓞 K)).mpr hv
    rw [map_natCast,map_natCast] at he
    rw [wval_apply,map_natCast,← map_natCast (algebraMap (v.adicCompletion K) (L (v.adicCompletion K))) D,
      av_ext]
    exact NNReal.eq he
  exact lift_solution ι d s hw (by omega) h


end
end SelOrder.Good
