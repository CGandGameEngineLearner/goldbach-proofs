import Power10Common
import Power10Block04_L0_23
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11072 : Covered 5804916742 5809111046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11080 : Covered 5809111046 5813305350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11088 : Covered 5813305350 5817499654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11096 : Covered 5817499654 5821693958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11104 : Covered 5821693958 5825888262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11112 : Covered 5825888262 5830082566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11120 : Covered 5830082566 5834276870 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11120
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11128 : Covered 5834276870 5838471174 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11128
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
