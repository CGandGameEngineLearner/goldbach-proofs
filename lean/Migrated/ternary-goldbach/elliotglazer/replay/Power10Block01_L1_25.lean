import Power10Common
import Power10Block01_L0_25
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4000 : Covered 2097152006 2101346310 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4000
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4008 : Covered 2101346310 2105540614 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4008
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4016 : Covered 2105540614 2109734918 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4016
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4024 : Covered 2109734918 2113929222 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4024
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4032 : Covered 2113929222 2118123526 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4032
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4040 : Covered 2118123526 2122317830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4048 : Covered 2122317830 2126512134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4056 : Covered 2126512134 2130706438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
