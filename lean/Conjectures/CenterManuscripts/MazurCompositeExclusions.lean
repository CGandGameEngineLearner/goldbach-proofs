import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFourteen
import Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFifteen
import Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderSixteenReduction
import Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentyTwentyFour
import Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentyOne
import Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentySeven

theorem Conjectures.CenterManuscripts.MazurCompositeExclusions : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P ∉ ([14, 15, 16, 20, 21, 24, 27] : List ℕ)) := by
  classical
  intro E _ P hmem
  have hE : E.map (algebraMap ℚ ℚ) = E := by
    rw [Algebra.algebraMap_self, WeierstrassCurve.map_id]
  let e : E.toAffine.Point ≃+ (E.map (algebraMap ℚ ℚ)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.equivOfEq hE.symm
  let Q : (E.map (algebraMap ℚ ℚ)).toAffine.Point := e P
  have hord : addOrderOf Q = addOrderOf P :=
    addOrderOf_injective e.toAddMonoidHom e.injective P
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h
  · exact MazurTorsion.Kubert.no_rational_point_of_order_fourteen E Q (hord.trans h)
  · exact MazurTorsion.Kubert.no_rational_point_of_order_fifteen E Q (hord.trans h)
  · exact MazurTorsion.Kubert.no_rational_point_of_order_sixteen E P h
  · exact MazurTorsion.Kubert.no_rational_point_of_order_twenty E P h
  · exact MazurTorsion.Kubert.no_rational_point_of_order_twentyOne E P h
  · exact MazurTorsion.Kubert.no_rational_point_of_order_twenty_four E P h
  · exact MazurTorsion.Kubert.no_rational_point_of_order_twentySeven E P h
