import Budget
import LowerRatio_L19_0
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem lower_phi_ratio (q : ℕ) (hq : 2100 ≤ q) : 99*q < q.totient^2 := by
  by_cases h : q < 2331
  · exact j2100x2331 q hq h
  · have hh := phi_ratio q (by omega); omega
end LowerDenominators

end GoldbachEnergy