import Power10Common
import Power10Block04_L0_13
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part10432 : Covered 5469372422 5473566726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10440 : Covered 5473566726 5477761030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10448 : Covered 5477761030 5481955334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10456 : Covered 5481955334 5486149638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10464 : Covered 5486149638 5490343942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10472 : Covered 5490343942 5494538246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10480 : Covered 5494538246 5498732550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10488 : Covered 5498732550 5502926854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
