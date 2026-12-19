module

public import EHP.Certificates.FiniteCircleData

@[expose] public section
namespace EHP.Certificates.FiniteCircle

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def row27 : FiniteCircleRow :=
  ⟨49/60, 3, 739/1000, 1/93312, 2217/2450,
    [⟨19636553/583200000, 65452801/100000000, 99943299/100000000⟩,
     ⟨6733/100000, 551231/625000, 24943269/25000000⟩]⟩

theorem checked27 : row27.valid 27 ∧ (27:ℚ)/3≤row27.slope^2 := by decide +kernel

end EHP.Certificates.FiniteCircle
