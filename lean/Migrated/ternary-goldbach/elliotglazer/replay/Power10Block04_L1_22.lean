import Power10Common
import Power10Block04_L0_22
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11008 : Covered 5771362310 5775556614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11016 : Covered 5775556614 5779750918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11024 : Covered 5779750918 5783945222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11032 : Covered 5783945222 5788139526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11040 : Covered 5788139526 5792333830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11048 : Covered 5792333830 5796528134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11056 : Covered 5796528134 5800722438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11064 : Covered 5800722438 5804916742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
