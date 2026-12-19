module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row8 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 8, 15, 22, 28, 34, 39, 43, 47, 51, 55, 58, 61, 64, 67, 69, 72, 74, 76, 78, 80, 82, 84, 85, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 101, 102, 103, 103, 104, 105, 105, 106, 106, 106, 107, 107, 107, 107, 107, 108, 108, 108, 109, 110, 111]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked8 : ∀ y : Fin 65, OcticGridHeight 8 y (row8.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
