module

public import EHP.Certificates.NonicDescentCaps

@[expose] public section
namespace EHP.Certificates.NonicDescentStrips

def row1 : Array ℕ := #[0, 0, 0, 0, 0, 7, 23, 35, 44, 52, 59, 64, 69, 73, 77, 80, 83, 86, 88, 91, 92, 94, 96, 97, 99, 100, 101, 102, 103, 103, 104, 104, 104, 105, 105, 106, 108]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem checked1 : ∀ y : Fin 37, NonicDescentHeight 1 y (row1.getD y 0) := by
  decide +kernel

end EHP.Certificates.NonicDescentStrips
