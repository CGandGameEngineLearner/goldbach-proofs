import Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFourteenModel
import Conjectures.CenterManuscripts.MazurCompositeExclusions.XOneFourteenReduction

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

theorem no_rational_point_of_order_fourteen
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 14 := by
  intro hQ
  obtain ⟨b, c, hmodel, hU0, hU4, hU8⟩ :=
    exists_orderFourteenModel_of_exact_order E Q hQ
  rcases
      XOneFourteen.point_abscissa_eq_zero_four_or_eight
        hmodel with h | h | h
  · exact hU0 h
  · exact hU4 h
  · exact hU8 h

theorem rationalPoint_addOrderOf_ne_fourteen
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 14 :=
  no_rational_point_of_order_fourteen E Q

end MazurTorsion.Kubert
