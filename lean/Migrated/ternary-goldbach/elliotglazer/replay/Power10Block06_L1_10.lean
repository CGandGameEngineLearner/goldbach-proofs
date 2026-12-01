import Power10Common
import Power10Block06_L0_10
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15040 : Covered 7885291526 7889485830 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15040
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15048 : Covered 7889485830 7893680134 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15048
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15056 : Covered 7893680134 7897874438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15064 : Covered 7897874438 7902068742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15072 : Covered 7902068742 7906263046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15080 : Covered 7906263046 7910457350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15088 : Covered 7910457350 7914651654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15096 : Covered 7914651654 7918845958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
