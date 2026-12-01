import Power10Common
import Power10Block01_L0_37
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4768 : Covered 2499805190 2503999494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4776 : Covered 2503999494 2508193798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4784 : Covered 2508193798 2512388102 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4784
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4792 : Covered 2512388102 2516582406 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4792
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end SmallGoldbach.Power10
