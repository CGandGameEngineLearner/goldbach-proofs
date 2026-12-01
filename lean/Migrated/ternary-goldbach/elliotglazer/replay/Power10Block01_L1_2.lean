import Power10Common
import Power10Block01_L0_2
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2528 : Covered 1325400070 1329594374 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2528
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2536 : Covered 1329594374 1333788678 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2536
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2544 : Covered 1333788678 1337982982 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2544
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2552 : Covered 1337982982 1342177286 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2552
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2560 : Covered 1342177286 1346371590 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2560
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2568 : Covered 1346371590 1350565894 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2568
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2576 : Covered 1350565894 1354760198 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2576
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2584 : Covered 1354760198 1358954502 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2584
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
