module

public import EHP.Certificates.Generated.PeeledRoots.Degree017

@[expose] public section
namespace EHP.Certificates.PeeledRoots

/-- The table of rational coefficient bounds, with denominator `10^50`. -/
def peeledRow : ℕ → Array ℕ
  | 2 => caps2
  | 3 => caps3
  | 4 => caps4
  | 5 => caps5
  | 6 => caps6
  | 7 => caps7
  | 8 => caps8
  | 9 => caps9
  | 10 => caps10
  | 11 => caps11
  | 12 => caps12
  | 13 => caps13
  | 14 => caps14
  | 15 => caps15
  | 16 => caps16
  | 17 => caps17
  | _ => #[]

end EHP.Certificates.PeeledRoots
