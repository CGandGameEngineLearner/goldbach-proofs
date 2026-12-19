module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row11 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 2, 10, 18, 25, 31, 36, 41, 46, 50, 54, 57, 61, 64, 67, 69, 72, 74, 77, 79, 81, 83, 85, 87, 88, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 104, 105, 106, 106, 107, 108, 108, 108, 109, 109, 110, 110, 110, 110, 110, 110, 111, 111, 112, 113, 114]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked11 : ∀ y : Fin 65, OcticGridHeight 11 y (row11.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
