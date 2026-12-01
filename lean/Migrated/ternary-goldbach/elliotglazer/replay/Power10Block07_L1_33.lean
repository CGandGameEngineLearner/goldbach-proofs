import Power10Common
import Power10Block07_L0_33
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18912 : Covered 9915334662 9919528966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18920 : Covered 9919528966 9923723270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18928 : Covered 9923723270 9927917574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18936 : Covered 9927917574 9932111878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18944 : Covered 9932111878 9936306182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18952 : Covered 9936306182 9940500486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18960 : Covered 9940500486 9944694790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18968 : Covered 9944694790 9948889094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
