import LowerPrefix
import GoldbachBand06Prefix
open TernaryGoldbach
namespace GoldbachFinite

theorem ternary_through_quadrillion : TernaryGoldbachUpTo (10^15+4) :=
  through_quadrillion SmallGoldbach.GoldbachBand06.binaryGoldbachUpTo

#print axioms ternary_through_quadrillion
end GoldbachFinite
