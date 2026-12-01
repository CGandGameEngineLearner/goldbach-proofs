import Power10Common
import Power10Block04_L0_11
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10304 : Covered 5402263558 5406457862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10312 : Covered 5406457862 5410652166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10320 : Covered 5410652166 5414846470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10328 : Covered 5414846470 5419040774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10336 : Covered 5419040774 5423235078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10344 : Covered 5423235078 5427429382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10352 : Covered 5427429382 5431623686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10360 : Covered 5431623686 5435817990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
