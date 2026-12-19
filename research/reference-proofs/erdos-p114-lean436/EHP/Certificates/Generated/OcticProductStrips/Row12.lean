module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row12 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 2, 11, 18, 25, 31, 37, 42, 46, 50, 54, 58, 61, 64, 67, 70, 73, 75, 77, 80, 82, 84, 85, 87, 89, 90, 92, 93, 95, 96, 97, 98, 99, 101, 102, 102, 103, 104, 105, 106, 106, 107, 108, 108, 109, 109, 109, 110, 110, 110, 111, 111, 111, 111, 111, 112, 113, 114, 115]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked12 : ∀ y : Fin 65, OcticGridHeight 12 y (row12.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
