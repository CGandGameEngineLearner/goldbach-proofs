import Power10Common
import Power10Block04_L0_28
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11392 : Covered 5972688902 5976883206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11400 : Covered 5976883206 5981077510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11408 : Covered 5981077510 5985271814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11416 : Covered 5985271814 5989466118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11424 : Covered 5989466118 5993660422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11432 : Covered 5993660422 5997854726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11440 : Covered 5997854726 6002049030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11448 : Covered 6002049030 6006243334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
