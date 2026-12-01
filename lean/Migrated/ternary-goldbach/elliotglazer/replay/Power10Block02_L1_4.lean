import Power10Common
import Power10Block02_L0_4
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5056 : Covered 2650800134 2654994438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5064 : Covered 2654994438 2659188742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5072 : Covered 2659188742 2663383046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5080 : Covered 2663383046 2667577350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5088 : Covered 2667577350 2671771654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5096 : Covered 2671771654 2675965958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5104 : Covered 2675965958 2680160262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5112 : Covered 2680160262 2684354566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
