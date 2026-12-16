module

public import EHP.Certificates.FiniteCircleData

@[expose] public section
namespace EHP.Certificates

/-- Each cell starts at the previous endpoint. The last cell must reach
the requested upper bound, with both endpoints included. -/
def DiameterCell.covers (n : ℕ) (L K gap right : ℚ) : ℚ → List DiameterCell → Bool
  | _, [] => false
  | a, c::cs => decide (c.valid n L K gap a) &&
      (decide (right ≤ c.upper) || DiameterCell.covers n L K gap right c.upper cs)

end EHP.Certificates
