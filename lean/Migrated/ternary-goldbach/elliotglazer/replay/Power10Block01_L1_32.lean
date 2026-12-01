import Power10Common
import Power10Block01_L0_32
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4448 : Covered 2332033030 2336227334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4456 : Covered 2336227334 2340421638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4464 : Covered 2340421638 2344615942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4472 : Covered 2344615942 2348810246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4480 : Covered 2348810246 2353004550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4488 : Covered 2353004550 2357198854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4496 : Covered 2357198854 2361393158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4504 : Covered 2361393158 2365587462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
