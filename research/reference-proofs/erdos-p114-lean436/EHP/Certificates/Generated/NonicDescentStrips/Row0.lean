module

public import EHP.Certificates.NonicDescentCaps

@[expose] public section
namespace EHP.Certificates.NonicDescentStrips

def row0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked0 : ∀ y : Fin 37, NonicDescentHeight 0 y (row0.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips
