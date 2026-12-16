module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row1 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 9, 14, 19, 23, 27, 30, 33, 36, 39, 42, 44, 47, 49, 51, 53, 55, 56, 58, 60, 61, 62, 64, 65, 66, 67, 68, 70, 70, 71, 72, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 79, 80, 80, 80, 80, 80, 80, 81, 82, 83, 83]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked1 : ∀ y : Fin 65, OcticGridHeight 1 y (row1.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
