import Power10Common
import Power10Block01_L0_0
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2400 : Covered 1258291206 1262485510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2408 : Covered 1262485510 1266679814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2416 : Covered 1266679814 1270874118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2424 : Covered 1270874118 1275068422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2432 : Covered 1275068422 1279262726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2440 : Covered 1279262726 1283457030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2448 : Covered 1283457030 1287651334 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2448
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2456 : Covered 1287651334 1291845638 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2456
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
