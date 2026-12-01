import Power10Common
import Power10Block00_L0_22
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1408 : Covered 738197510 742391814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1416 : Covered 742391814 746586118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1424 : Covered 746586118 750780422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1432 : Covered 750780422 754974726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1440 : Covered 754974726 759169030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1448 : Covered 759169030 763363334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1456 : Covered 763363334 767557638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1464 : Covered 767557638 771751942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
