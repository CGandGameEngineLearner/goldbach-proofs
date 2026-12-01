import Power10Common
import Power10Block06_L0_26
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16064 : Covered 8422162438 8426356742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16072 : Covered 8426356742 8430551046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16080 : Covered 8430551046 8434745350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16088 : Covered 8434745350 8438939654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16096 : Covered 8438939654 8443133958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16104 : Covered 8443133958 8447328262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16112 : Covered 8447328262 8451522566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16120 : Covered 8451522566 8455716870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
