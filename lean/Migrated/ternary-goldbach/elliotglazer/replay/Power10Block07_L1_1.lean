import Power10Common
import Power10Block07_L0_1
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16864 : Covered 8841592838 8845787142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16872 : Covered 8845787142 8849981446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16880 : Covered 8849981446 8854175750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16888 : Covered 8854175750 8858370054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16896 : Covered 8858370054 8862564358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16904 : Covered 8862564358 8866758662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16912 : Covered 8866758662 8870952966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16920 : Covered 8870952966 8875147270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
