import Budget
open Real
namespace GoldbachEnergy
namespace LowerDenominators

theorem step {p m u w v : Nat} (hp : p.Prime) (he : p*m=u) (hm : m.totient=w)
    (hv : timesPhi p m w = v) : u.totient = v := by
  rw [← he, ← timesPhi_eq hp, hm, hv]
theorem phi1 : Nat.totient 1=1 := Nat.totient_one
def Covered (lo hi : ℕ) := ∀ k, lo ≤ k → k < hi → 99*k < k.totient^2
end LowerDenominators

end GoldbachEnergy