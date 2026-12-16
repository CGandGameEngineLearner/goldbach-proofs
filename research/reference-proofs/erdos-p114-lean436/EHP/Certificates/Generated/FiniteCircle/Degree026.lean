module

public import EHP.Certificates.FiniteCircleData

@[expose] public section
namespace EHP.Certificates.FiniteCircle

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def row26 : FiniteCircleRow :=
  ⟨49/60, 294392029/100000000, 739/1000, 1/86528, 2217/2450,
    [⟨20129839/1081600000, 64581683/100000000, 99982679/100000000⟩,
     ⟨20123589/540800000, 85793193/100000000, 99930743/100000000⟩,
     ⟨7441/100000, 17622021/20000000, 99722773/100000000⟩]⟩

theorem checked26 : row26.valid 26 ∧ (26:ℚ)/3≤row26.slope^2 := by decide +kernel

end EHP.Certificates.FiniteCircle
