module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row13 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 3, 11, 19, 26, 32, 37, 42, 47, 51, 55, 58, 62, 65, 68, 70, 73, 75, 78, 80, 82, 84, 86, 88, 89, 91, 92, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 105, 106, 107, 107, 108, 109, 109, 110, 110, 110, 111, 111, 111, 111, 111, 112, 112, 112, 113, 114, 115]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked13 : ∀ y : Fin 65, OcticGridHeight 13 y (row13.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
