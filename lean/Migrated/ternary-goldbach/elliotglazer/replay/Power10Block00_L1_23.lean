import Power10Common
import Power10Block00_L0_23
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1472 : Covered 771751942 775946246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1480 : Covered 775946246 780140550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1488 : Covered 780140550 784334854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1496 : Covered 784334854 788529158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1504 : Covered 788529158 792723462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1512 : Covered 792723462 796917766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1520 : Covered 796917766 801112070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1528 : Covered 801112070 805306374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
