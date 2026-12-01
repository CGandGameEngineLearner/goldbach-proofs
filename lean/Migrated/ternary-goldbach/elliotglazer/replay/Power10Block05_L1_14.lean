import Power10Common
import Power10Block05_L0_14
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12896 : Covered 6761218054 6765412358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12904 : Covered 6765412358 6769606662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12912 : Covered 6769606662 6773800966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12920 : Covered 6773800966 6777995270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12928 : Covered 6777995270 6782189574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12936 : Covered 6782189574 6786383878 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12936
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12944 : Covered 6786383878 6790578182 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12944
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12952 : Covered 6790578182 6794772486 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12952
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
