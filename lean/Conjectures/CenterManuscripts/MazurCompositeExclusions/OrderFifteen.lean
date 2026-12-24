import Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFifteenModel
import Conjectures.CenterManuscripts.MazurCompositeExclusions.XOneFifteenReduction

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

theorem no_rational_point_of_order_fifteen
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 15 := by
  intro hQ
  obtain ⟨b, c, hmodel, hU0, hU4⟩ :=
    exists_orderFifteenModel_of_exact_order E Q hQ
  rcases XOneFifteen.point_abscissa_eq_zero_or_four hmodel with h | h
  · exact hU0 h
  · exact hU4 h

theorem rationalPoint_addOrderOf_ne_fifteen
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 15 :=
  no_rational_point_of_order_fifteen E Q

end MazurTorsion.Kubert
