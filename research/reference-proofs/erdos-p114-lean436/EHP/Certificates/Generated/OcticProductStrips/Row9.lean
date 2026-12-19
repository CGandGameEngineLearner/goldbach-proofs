module

public import EHP.Certificates.OcticStripData

@[expose] public section
namespace EHP.Certificates.OcticProductStrips

def row9 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 9, 16, 23, 29, 35, 40, 44, 48, 52, 56, 59, 62, 65, 68, 70, 73, 75, 77, 79, 81, 83, 85, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 103, 104, 105, 105, 106, 106, 107, 107, 108, 108, 108, 108, 109, 109, 109, 109, 109, 110, 111, 112]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem checked9 : ∀ y : Fin 65, OcticGridHeight 9 y (row9.getD y 0) := by
  decide +kernel

end EHP.Certificates.OcticProductStrips
