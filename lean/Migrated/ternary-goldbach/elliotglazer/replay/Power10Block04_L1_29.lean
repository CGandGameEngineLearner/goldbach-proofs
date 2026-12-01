import Power10Common
import Power10Block04_L0_29
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11456 : Covered 6006243334 6010437638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11464 : Covered 6010437638 6014631942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11472 : Covered 6014631942 6018826246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11480 : Covered 6018826246 6023020550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11488 : Covered 6023020550 6027214854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11496 : Covered 6027214854 6031409158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11504 : Covered 6031409158 6035603462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11512 : Covered 6035603462 6039797766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
