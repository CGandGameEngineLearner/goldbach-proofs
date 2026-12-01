import Power10Common
import Power10Block04_L0_6
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9984 : Covered 5234491398 5238685702 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9984
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9992 : Covered 5238685702 5242880006 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9992
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10000 : Covered 5242880006 5247074310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10008 : Covered 5247074310 5251268614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10016 : Covered 5251268614 5255462918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10024 : Covered 5255462918 5259657222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10032 : Covered 5259657222 5263851526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part10040 : Covered 5263851526 5268045830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows10040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
