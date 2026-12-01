import GoldbachBand06Prefix
import ProductSuffix109052683264
namespace SmallGoldbach.ProductPrefix109052683264

theorem binaryGoldbachUpTo : ∀ n : Nat, Even n → 4 ≤ n → n ≤ 109052683264 → ∃ p q : Nat, p.Prime ∧ q.Prime ∧ p+q=n := by
  intro n he h4 hh
  by_cases h : n ≤ 100328530944
  · exact GoldbachBand06.binaryGoldbachUpTo n he h4 h
  · obtain ⟨k,hk⟩ := he
    exact ProductSuffix109052683264.covered n (by omega) (by omega) (by omega)

#print axioms binaryGoldbachUpTo
end SmallGoldbach.ProductPrefix109052683264
