module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row2 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 12, 18, 23, 27, 32, 35, 39, 42, 45, 48, 51, 53, 56, 58, 60, 62, 64, 65, 67, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 83, 84, 85, 85, 86, 87, 87, 88, 88, 88, 89, 89, 89, 89, 90, 90, 90, 90, 90, 91, 92, 93]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked2 : ∀ y : Fin 65, OcticGridHeight 2 y (row2.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
