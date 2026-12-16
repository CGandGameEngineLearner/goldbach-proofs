module

public import EHP.Certificates.FiniteCircleData

@[expose] public section
namespace EHP.Certificates.FiniteCircle

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def row22 : FiniteCircleRow :=
  ⟨49/60, 270801281/100000000, 739/1000, 1/61952, 2217/2450,
    [⟨21505667/1548800000, 15139771/25000000, 99990359/100000000⟩,
     ⟨21493167/774400000, 20583101/25000000, 24990369/25000000⟩,
     ⟨21486917/387200000, 84965477/100000000, 99845907/100000000⟩,
     ⟨11097/100000, 87683917/100000000, 795059/800000⟩]⟩

theorem checked22 : row22.valid 22 ∧ (22:ℚ)/3≤row22.slope^2 := by decide +kernel

end EHP.Certificates.FiniteCircle
