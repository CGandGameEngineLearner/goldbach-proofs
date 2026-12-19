module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row4 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 15, 21, 26, 31, 36, 40, 44, 47, 51, 54, 57, 59, 62, 64, 66, 68, 70, 72, 74, 76, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 92, 93, 94, 95, 95, 96, 96, 97, 97, 98, 98, 98, 99, 99, 99, 99, 99, 99, 100, 101, 102, 103]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked4 : ∀ y : Fin 65, OcticGridHeight 4 y (row4.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
