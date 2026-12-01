import Power10Common
import Power10Block01_L0_1
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2464 : Covered 1291845638 1296039942 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2464
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2472 : Covered 1296039942 1300234246 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2472
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2480 : Covered 1300234246 1304428550 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2480
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2488 : Covered 1304428550 1308622854 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2488
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2496 : Covered 1308622854 1312817158 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2496
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2504 : Covered 1312817158 1317011462 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2504
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2512 : Covered 1317011462 1321205766 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2512
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2520 : Covered 1321205766 1325400070 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2520
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
