module

public import EHP.Certificates.FiniteCircleData

@[expose] public section
namespace EHP.Certificates.FiniteCircle

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def row21 : FiniteCircleRow :=
  ⟨49/60, 66143783/25000000, 739/1000, 1/56448, 2217/2450,
    [⟨3093401/201600000, 59392419/100000000, 99988227/100000000⟩,
     ⟨7213769/235200000, 40981369/50000000, 49976477/50000000⟩,
     ⟨21635057/352800000, 84710897/100000000, 6238237/6250000⟩,
     ⟨12263/100000, 43776201/50000000, 19849049/20000000⟩]⟩

theorem checked21 : row21.valid 21 ∧ (21:ℚ)/3≤row21.slope^2 := by decide +kernel

end EHP.Certificates.FiniteCircle
