module

public import EHP.Certificates.FiniteCircleData

@[expose] public section
namespace EHP.Certificates.FiniteCircle

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def row23 : FiniteCircleRow :=
  ⟨49/60, 276887463/100000000, 739/1000, 1/67712, 2217/2450,
    [⟨21258247/846400000, 61655391/100000000, 49984227/50000000⟩,
     ⟨21251997/423200000, 21299661/25000000, 99873831/100000000⟩,
     ⟨5021/50000, 87804221/100000000, 99494513/100000000⟩]⟩

theorem checked23 : row23.valid 23 ∧ (23:ℚ)/3≤row23.slope^2 := by decide +kernel

end EHP.Certificates.FiniteCircle
