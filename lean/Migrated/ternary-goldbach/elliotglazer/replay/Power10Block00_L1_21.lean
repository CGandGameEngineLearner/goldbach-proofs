import Power10Common
import Power10Block00_L0_21
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1344 : Covered 704643078 708837382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1352 : Covered 708837382 713031686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1360 : Covered 713031686 717225990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1368 : Covered 717225990 721420294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1376 : Covered 721420294 725614598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1384 : Covered 725614598 729808902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1392 : Covered 729808902 734003206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1400 : Covered 734003206 738197510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
