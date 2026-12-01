import Power10Common
import Power10Block01_L0_3
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2592 : Covered 1358954502 1363148806 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2592
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2600 : Covered 1363148806 1367343110 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2600
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2608 : Covered 1367343110 1371537414 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2608
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2616 : Covered 1371537414 1375731718 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2616
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2624 : Covered 1375731718 1379926022 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2624
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2632 : Covered 1379926022 1384120326 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2632
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2640 : Covered 1384120326 1388314630 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2640
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2648 : Covered 1388314630 1392508934 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2648
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
