module

public import EHP.Certificates.NonicDescentCaps

@[expose] public section
namespace EHP.Certificates.NonicDescentStrips

def row6 : Array ℕ := #[0, 0, 0, 2, 21, 34, 44, 53, 60, 67, 73, 79, 83, 88, 91, 95, 98, 100, 103, 105, 107, 109, 111, 112, 113, 115, 116, 117, 117, 118, 119, 119, 119, 120, 120, 121, 123]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked6 : ∀ y : Fin 37, NonicDescentHeight 6 y (row6.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips
