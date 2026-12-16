module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row3 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 11, 17, 23, 28, 32, 37, 40, 44, 47, 50, 53, 56, 58, 61, 63, 65, 67, 69, 71, 72, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 89, 90, 91, 91, 92, 93, 93, 93, 94, 94, 94, 95, 95, 95, 95, 95, 95, 96, 97, 98, 99]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked3 : ∀ y : Fin 65, OcticGridHeight 3 y (row3.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
