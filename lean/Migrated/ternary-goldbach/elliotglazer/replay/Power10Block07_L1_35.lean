import Power10Common
import Power10Block07_L0_35
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part19040 : Covered 9982443526 9986637830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows19040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part19048 : Covered 9986637830 9990832134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows19048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part19056 : Covered 9990832134 9995026438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows19056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part19064 : Covered 9995026438 9999220742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows19064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part19072 : Covered 9999220742 10000000002 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows19072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
