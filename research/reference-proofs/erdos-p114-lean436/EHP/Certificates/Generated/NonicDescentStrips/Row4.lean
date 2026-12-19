module

public import EHP.Certificates.NonicDescentCaps

@[expose] public section
namespace EHP.Certificates.NonicDescentStrips

def row4 : Array ℕ := #[0, 0, 0, 0, 13, 26, 37, 48, 57, 64, 71, 76, 81, 85, 89, 92, 95, 98, 100, 103, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 116, 117, 117, 117, 117, 119, 120]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked4 : ∀ y : Fin 37, NonicDescentHeight 4 y (row4.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips
