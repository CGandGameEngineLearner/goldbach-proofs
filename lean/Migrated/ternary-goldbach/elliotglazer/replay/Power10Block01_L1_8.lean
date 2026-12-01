import Power10Common
import Power10Block01_L0_8
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2912 : Covered 1526726662 1530920966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2920 : Covered 1530920966 1535115270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2928 : Covered 1535115270 1539309574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2936 : Covered 1539309574 1543503878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2944 : Covered 1543503878 1547698182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2952 : Covered 1547698182 1551892486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2960 : Covered 1551892486 1556086790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2968 : Covered 1556086790 1560281094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
