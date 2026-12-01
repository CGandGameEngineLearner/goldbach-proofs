import Power10Common
import Power10Block01_L0_10
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3040 : Covered 1593835526 1598029830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3048 : Covered 1598029830 1602224134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3056 : Covered 1602224134 1606418438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3064 : Covered 1606418438 1610612742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3072 : Covered 1610612742 1614807046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3080 : Covered 1614807046 1619001350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3088 : Covered 1619001350 1623195654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3096 : Covered 1623195654 1627389958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
