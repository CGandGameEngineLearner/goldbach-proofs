import Power10Common
import Power10Block00_L0_20
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1280 : Covered 671088646 675282950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1288 : Covered 675282950 679477254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1296 : Covered 679477254 683671558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1304 : Covered 683671558 687865862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1312 : Covered 687865862 692060166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1320 : Covered 692060166 696254470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1328 : Covered 696254470 700448774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1336 : Covered 700448774 704643078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
