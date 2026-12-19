module

public import EHP.Certificates.FiniteCircleData

@[expose] public section
namespace EHP.Certificates.FiniteCircle

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def row20 : FiniteCircleRow :=
  ⟨49/60, 25819889/10000000, 739/1000, 1/51200, 2217/2450,
    [⟨869203/102400000, 5814823/10000000, 99996397/100000000⟩,
     ⟨868203/51200000, 1575691/2000000, 99985621/100000000⟩,
     ⟨867703/25600000, 81558187/100000000, 99942541/100000000⟩,
     ⟨867453/12800000, 42215949/50000000, 49885049/50000000⟩,
     ⟨2602109/25600000, 87408123/100000000, 49741037/50000000⟩,
     ⟨847/6250, 89197827/100000000, 99077461/100000000⟩]⟩

theorem checked20 : row20.valid 20 ∧ (20:ℚ)/3≤row20.slope^2 := by decide +kernel

end EHP.Certificates.FiniteCircle
