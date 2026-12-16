module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row5 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 3, 10, 17, 23, 29, 34, 38, 42, 46, 50, 53, 56, 59, 62, 64, 67, 69, 71, 73, 75, 77, 79, 80, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 94, 95, 96, 97, 97, 98, 99, 99, 100, 100, 100, 101, 101, 101, 102, 102, 102, 102, 102, 103, 104, 104, 105]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked5 : ∀ y : Fin 65, OcticGridHeight 5 y (row5.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
