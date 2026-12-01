import Power10Common
import Power10Block04_L0_37
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11968 : Covered 6274678790 6278873094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11976 : Covered 6278873094 6283067398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11984 : Covered 6283067398 6287261702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11992 : Covered 6287261702 6291456006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end SmallGoldbach.Power10
