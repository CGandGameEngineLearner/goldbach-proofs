import Power10Common
import Power10Block05_L0_5
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12320 : Covered 6459228166 6463422470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12328 : Covered 6463422470 6467616774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12336 : Covered 6467616774 6471811078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12344 : Covered 6471811078 6476005382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12352 : Covered 6476005382 6480199686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12360 : Covered 6480199686 6484393990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12368 : Covered 6484393990 6488588294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12376 : Covered 6488588294 6492782598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
