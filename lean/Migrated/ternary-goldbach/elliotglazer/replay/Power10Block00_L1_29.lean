import Power10Common
import Power10Block00_L0_29
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part1856 : Covered 973078534 977272838 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1856
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1864 : Covered 977272838 981467142 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1864
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1872 : Covered 981467142 985661446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1880 : Covered 985661446 989855750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1888 : Covered 989855750 994050054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1896 : Covered 994050054 998244358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1904 : Covered 998244358 1002438662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part1912 : Covered 1002438662 1006632966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows1912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
