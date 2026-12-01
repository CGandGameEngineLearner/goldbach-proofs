import Power10Common
import Power10Block03_L0_10
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7840 : Covered 4110417926 4114612230 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7840
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7848 : Covered 4114612230 4118806534 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7848
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7856 : Covered 4118806534 4123000838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7864 : Covered 4123000838 4127195142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7872 : Covered 4127195142 4131389446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7880 : Covered 4131389446 4135583750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7888 : Covered 4135583750 4139778054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7896 : Covered 4139778054 4143972358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
