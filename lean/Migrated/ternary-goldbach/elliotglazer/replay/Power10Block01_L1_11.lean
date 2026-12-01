import Power10Common
import Power10Block01_L0_11
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3104 : Covered 1627389958 1631584262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3112 : Covered 1631584262 1635778566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3120 : Covered 1635778566 1639972870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3128 : Covered 1639972870 1644167174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3136 : Covered 1644167174 1648361478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3144 : Covered 1648361478 1652555782 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3144
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3152 : Covered 1652555782 1656750086 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3152
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3160 : Covered 1656750086 1660944390 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
