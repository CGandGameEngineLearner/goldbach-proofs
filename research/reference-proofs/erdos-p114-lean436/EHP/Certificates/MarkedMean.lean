module

public import EHP.Certificates.PeeledCoefficientData

@[expose] public section
namespace EHP.Certificates

/-- Coefficient bound for a marked root of relative modulus in [lo, hi]
and k remaining roots with total relative modulus at most 1000/433-lo. -/
def markedMeanCap (k : ℕ) (lo hi : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 =>
    let u := (1000/433-lo)/(k:ℚ)
    (Nat.fast_choose k (j+1):ℚ)*u^(j+1) + hi*(Nat.fast_choose k j:ℚ)*u^j

end EHP.Certificates
