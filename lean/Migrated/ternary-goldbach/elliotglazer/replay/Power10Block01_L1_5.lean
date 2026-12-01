import Power10Common
import Power10Block01_L0_5
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2720 : Covered 1426063366 1430257670 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2720
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2728 : Covered 1430257670 1434451974 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2728
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2736 : Covered 1434451974 1438646278 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2736
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2744 : Covered 1438646278 1442840582 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2744
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2752 : Covered 1442840582 1447034886 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2752
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2760 : Covered 1447034886 1451229190 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2760
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2768 : Covered 1451229190 1455423494 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2768
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2776 : Covered 1455423494 1459617798 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2776
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
