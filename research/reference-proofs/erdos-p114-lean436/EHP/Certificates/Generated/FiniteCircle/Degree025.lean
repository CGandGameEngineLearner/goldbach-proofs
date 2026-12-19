module

public import EHP.Certificates.FiniteCircleData

@[expose] public section
namespace EHP.Certificates.FiniteCircle

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def row25 : FiniteCircleRow :=
  ⟨49/60, 57735027/20000000, 739/1000, 1/80000, 2217/2450,
    [⟨32907/1600000, 63661431/100000000, 99978847/100000000⟩,
     ⟨32897/800000, 2140261/2500000, 12489427/12500000⟩,
     ⟨8223/100000, 88016207/100000000, 99661337/100000000⟩]⟩

theorem checked25 : row25.valid 25 ∧ (25:ℚ)/3≤row25.slope^2 := by decide +kernel

end EHP.Certificates.FiniteCircle
