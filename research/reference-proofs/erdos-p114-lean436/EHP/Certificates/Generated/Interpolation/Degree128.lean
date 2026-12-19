module

public import EHP.Certificates.FiniteInterpolationData

@[expose] public section
namespace EHP.Certificates.Interpolation

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def row128 : InterpolationRow :=
  ⟨19, 61/100, 3/20, 7/50, 1/25, 1, 107/500, 1208925819614629174706176, #[0, 86862943, 125785330, 121432291, 87922423, 50927821, 24582684, 10170837, 3682071, 1184882, 343163, 90351, 21806, 4858, 1005, 194, 35, 6, 1]⟩

theorem checked128 : row128.valid 128 := by
  decide +kernel

end EHP.Certificates.Interpolation
