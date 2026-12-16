module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row7 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 6, 14, 21, 27, 32, 37, 42, 46, 50, 53, 57, 60, 63, 65, 68, 70, 73, 75, 77, 79, 81, 82, 84, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 98, 99, 100, 101, 101, 102, 103, 103, 104, 104, 104, 105, 105, 105, 106, 106, 106, 106, 106, 107, 108, 109, 109]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked7 : ∀ y : Fin 65, OcticGridHeight 7 y (row7.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
