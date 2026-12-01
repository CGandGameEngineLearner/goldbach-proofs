import Power10Common
import Power10Block02_L0_1
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4864 : Covered 2550136838 2554331142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4872 : Covered 2554331142 2558525446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4880 : Covered 2558525446 2562719750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4888 : Covered 2562719750 2566914054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4896 : Covered 2566914054 2571108358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4904 : Covered 2571108358 2575302662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4912 : Covered 2575302662 2579496966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4920 : Covered 2579496966 2583691270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
