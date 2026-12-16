module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row10 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 1, 10, 17, 24, 30, 36, 40, 45, 49, 53, 57, 60, 63, 66, 69, 71, 74, 76, 78, 80, 82, 84, 86, 87, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 104, 105, 106, 106, 107, 107, 108, 108, 108, 109, 109, 109, 109, 110, 110, 110, 110, 111, 112, 113]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked10 : ∀ y : Fin 65, OcticGridHeight 10 y (row10.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
