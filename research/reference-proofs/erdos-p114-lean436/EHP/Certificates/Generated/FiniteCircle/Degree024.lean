module

public import EHP.Certificates.FiniteCircleData

@[expose] public section
namespace EHP.Certificates.FiniteCircle

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def row24 : FiniteCircleRow :=
  ⟨49/60, 282842713/100000000, 739/1000, 1/73728, 2217/2450,
    [⟨6981941/307200000, 1958989/3125000, 99974169/100000000⟩,
     ⟨20939573/460800000, 2669151/3125000, 49948349/50000000⟩,
     ⟨9087/100000, 43957263/50000000, 24896569/25000000⟩]⟩

theorem checked24 : row24.valid 24 ∧ (24:ℚ)/3≤row24.slope^2 := by decide +kernel

end EHP.Certificates.FiniteCircle
