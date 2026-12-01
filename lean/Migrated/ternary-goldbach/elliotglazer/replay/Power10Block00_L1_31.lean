import Power10Common
import Power10Block00_L0_31
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1984 : Covered 1040187398 1044381702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1992 : Covered 1044381702 1048576006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2000 : Covered 1048576006 1052770310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2008 : Covered 1052770310 1056964614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2016 : Covered 1056964614 1061158918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2024 : Covered 1061158918 1065353222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2032 : Covered 1065353222 1069547526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2040 : Covered 1069547526 1073741830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
