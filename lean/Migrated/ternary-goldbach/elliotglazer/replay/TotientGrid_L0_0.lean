import Totient
namespace GoldbachEnergy
set_option maxRecDepth 5000
set_option maxHeartbeats 0

theorem step {p m u w v : Nat} (hp : p.Prime) (he : p*m=u) (hm : m.totient=w)
    (hv : timesPhi p m w = v) : u.totient = v := by
  rw [← he, ← timesPhi_eq hp, hm, hv]
def Covered (lo hi : Nat) := ∀ m, lo ≤ m → m < hi → ok (2*m) (2*m).totient = true
theorem phi1 : Nat.totient 1 = 1 := Nat.totient_one
end GoldbachEnergy
