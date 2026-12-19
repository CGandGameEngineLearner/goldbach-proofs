module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row6 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 5, 12, 19, 25, 31, 36, 40, 44, 48, 52, 55, 58, 61, 64, 66, 69, 71, 73, 75, 77, 79, 81, 82, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 97, 98, 99, 100, 100, 101, 101, 102, 102, 103, 103, 103, 104, 104, 104, 104, 104, 104, 105, 106, 107, 108]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked6 : ∀ y : Fin 65, OcticGridHeight 6 y (row6.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
