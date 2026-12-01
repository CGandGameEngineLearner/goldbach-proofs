import Power10Common
import Power10Block02_L0_10
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5440 : Covered 2852126726 2856321030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5448 : Covered 2856321030 2860515334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5456 : Covered 2860515334 2864709638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5464 : Covered 2864709638 2868903942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5472 : Covered 2868903942 2873098246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5480 : Covered 2873098246 2877292550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5488 : Covered 2877292550 2881486854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5496 : Covered 2881486854 2885681158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
