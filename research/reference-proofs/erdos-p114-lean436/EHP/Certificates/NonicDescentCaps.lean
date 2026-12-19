module

public import EHP.Certificates.NonicStripData
public import EHP.Certificates.Generated.SignedVariance.Degree009

@[expose] public section
namespace EHP.Certificates

/-- Indices 2 through 7 are outward roundings from the three derivative
orders. At index 1 the entry is the modulus separating the variance
test from the reciprocal-root tests. -/
def nonicDescentCaps : ℕ → ℚ
  | 1 => 4/13
  | 2 => 1185/10000 | 3 => 192/10000 | 4 => 834/10000
  | 5 => 3258/10000 | 6 => 6070/10000 | 7 => 8196/10000
  | 9 => 1 | _ => 0

theorem nonic_descent_variance_lt_two :
    variancePolynomialMajorant (fun i : Fin 7 => nonicDescentCaps (i.val+1))
      SignedVariance.terms9 < 2 := by
  decide +kernel

abbrev NonicDescentHeight := NonicGridHeight nonicDescentCaps (4/13) 512

end EHP.Certificates
