module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row14 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 3, 11, 19, 26, 32, 37, 42, 47, 51, 55, 59, 62, 65, 68, 71, 73, 76, 78, 80, 82, 84, 86, 88, 89, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 106, 107, 108, 108, 109, 109, 110, 110, 111, 111, 111, 111, 112, 112, 112, 112, 112, 113, 114, 115]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked14 : ∀ y : Fin 65, OcticGridHeight 14 y (row14.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
