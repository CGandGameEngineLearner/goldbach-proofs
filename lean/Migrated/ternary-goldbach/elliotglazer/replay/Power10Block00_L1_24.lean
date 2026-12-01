import Power10Common
import Power10Block00_L0_24
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1536 : Covered 805306374 809500678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1544 : Covered 809500678 813694982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1552 : Covered 813694982 817889286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1560 : Covered 817889286 822083590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1568 : Covered 822083590 826277894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1576 : Covered 826277894 830472198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1584 : Covered 830472198 834666502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1592 : Covered 834666502 838860806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
