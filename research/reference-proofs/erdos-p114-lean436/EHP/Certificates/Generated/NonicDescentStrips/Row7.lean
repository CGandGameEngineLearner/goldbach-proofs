module

public import EHP.Certificates.NonicDescentCaps

@[expose] public section
namespace EHP.Certificates.NonicDescentStrips

def row7 : Array ℕ := #[0, 0, 0, 4, 22, 36, 46, 54, 61, 67, 74, 79, 84, 88, 92, 95, 98, 101, 103, 106, 108, 109, 111, 113, 114, 115, 116, 117, 118, 119, 119, 120, 120, 120, 120, 122, 123]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked7 : ∀ y : Fin 37, NonicDescentHeight 7 y (row7.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips
