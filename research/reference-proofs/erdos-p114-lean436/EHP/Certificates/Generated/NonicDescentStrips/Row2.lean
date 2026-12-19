module

public import EHP.Certificates.NonicDescentCaps

@[expose] public section
namespace EHP.Certificates.NonicDescentStrips

def row2 : Array ℕ := #[0, 0, 0, 0, 0, 16, 30, 42, 51, 59, 65, 71, 75, 80, 83, 87, 90, 92, 95, 97, 99, 101, 102, 104, 105, 106, 107, 108, 109, 110, 110, 111, 111, 111, 111, 113, 114]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked2 : ∀ y : Fin 37, NonicDescentHeight 2 y (row2.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips
