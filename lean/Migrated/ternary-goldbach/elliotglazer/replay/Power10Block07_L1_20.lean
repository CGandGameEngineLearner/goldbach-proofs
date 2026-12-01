import Power10Common
import Power10Block07_L0_20
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part18080 : Covered 9479127046 9483321350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18088 : Covered 9483321350 9487515654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18096 : Covered 9487515654 9491709958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18104 : Covered 9491709958 9495904262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18112 : Covered 9495904262 9500098566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18120 : Covered 9500098566 9504292870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18128 : Covered 9504292870 9508487174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part18136 : Covered 9508487174 9512681478 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows18136
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
