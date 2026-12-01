import FiniteAtHeight
import ProductPrefix126232552448

open Real TernaryGoldbach
namespace GoldbachFinite

theorem ternary_through_quintillion (rh : RiemannHypothesis) : TernaryGoldbachUpTo (10^18) := by
  apply through_height_of_rh rh (B:=126232552448) (by norm_num) (by norm_num) (by decide)
  · norm_num
  · exact SmallGoldbach.ProductPrefix126232552448.binaryGoldbachUpTo

#print axioms ternary_through_quintillion
end GoldbachFinite
