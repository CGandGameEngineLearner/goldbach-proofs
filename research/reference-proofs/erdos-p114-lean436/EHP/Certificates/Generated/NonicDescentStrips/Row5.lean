module

public import EHP.Certificates.NonicDescentCaps

@[expose] public section
namespace EHP.Certificates.NonicDescentStrips

def row5 : Array ℕ := #[0, 0, 0, 0, 18, 31, 41, 49, 58, 66, 72, 78, 82, 87, 90, 94, 97, 99, 102, 104, 106, 108, 110, 111, 112, 114, 115, 116, 117, 117, 118, 118, 118, 119, 119, 120, 122]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked5 : ∀ y : Fin 37, NonicDescentHeight 5 y (row5.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips
