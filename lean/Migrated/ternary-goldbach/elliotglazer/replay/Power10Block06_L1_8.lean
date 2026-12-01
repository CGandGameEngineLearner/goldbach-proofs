import Power10Common
import Power10Block06_L0_8
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14912 : Covered 7818182662 7822376966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14920 : Covered 7822376966 7826571270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14928 : Covered 7826571270 7830765574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14936 : Covered 7830765574 7834959878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14944 : Covered 7834959878 7839154182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14952 : Covered 7839154182 7843348486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14960 : Covered 7843348486 7847542790 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14960
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14968 : Covered 7847542790 7851737094 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14968
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
