import Power10Common
import Power10Block03_L0_29
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part9056 : Covered 4747952134 4752146438 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9056
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9064 : Covered 4752146438 4756340742 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9064
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9072 : Covered 4756340742 4760535046 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9072
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9080 : Covered 4760535046 4764729350 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9080
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9088 : Covered 4764729350 4768923654 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9088
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9096 : Covered 4768923654 4773117958 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9096
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9104 : Covered 4773117958 4777312262 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9104
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part9112 : Covered 4777312262 4781506566 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows9112
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
