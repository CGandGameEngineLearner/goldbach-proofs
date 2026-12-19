module

public import EHP.Certificates.NonicDescentCaps

@[expose] public section
namespace EHP.Certificates.NonicDescentStrips

def row3 : Array ℕ := #[0, 0, 0, 0, 4, 20, 34, 45, 55, 62, 69, 74, 79, 83, 87, 90, 93, 96, 98, 100, 102, 104, 106, 107, 109, 110, 111, 112, 113, 113, 114, 114, 115, 115, 115, 116, 118]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked3 : ∀ y : Fin 37, NonicDescentHeight 3 y (row3.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips
