import Power10Common
import Power10Block05_L0_15
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12960 : Covered 6794772486 6798966790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12968 : Covered 6798966790 6803161094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12976 : Covered 6803161094 6807355398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12984 : Covered 6807355398 6811549702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12992 : Covered 6811549702 6815744006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13000 : Covered 6815744006 6819938310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13008 : Covered 6819938310 6824132614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part13016 : Covered 6824132614 6828326918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows13016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
