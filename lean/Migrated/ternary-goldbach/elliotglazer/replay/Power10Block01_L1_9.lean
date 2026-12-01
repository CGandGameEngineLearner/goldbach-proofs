import Power10Common
import Power10Block01_L0_9
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2976 : Covered 1560281094 1564475398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2984 : Covered 1564475398 1568669702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2992 : Covered 1568669702 1572864006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3000 : Covered 1572864006 1577058310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3008 : Covered 1577058310 1581252614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3016 : Covered 1581252614 1585446918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3024 : Covered 1585446918 1589641222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3032 : Covered 1589641222 1593835526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
