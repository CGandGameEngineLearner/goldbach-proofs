import Power10Common
import Power10Block06_L0_9
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14976 : Covered 7851737094 7855931398 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14976
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14984 : Covered 7855931398 7860125702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14992 : Covered 7860125702 7864320006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15000 : Covered 7864320006 7868514310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15008 : Covered 7868514310 7872708614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15016 : Covered 7872708614 7876902918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15024 : Covered 7876902918 7881097222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15032 : Covered 7881097222 7885291526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
