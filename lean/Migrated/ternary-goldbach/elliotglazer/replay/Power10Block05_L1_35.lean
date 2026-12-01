import Power10Common
import Power10Block05_L0_35
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part14240 : Covered 7465861126 7470055430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14248 : Covered 7470055430 7474249734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14256 : Covered 7474249734 7478444038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14264 : Covered 7478444038 7482638342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14272 : Covered 7482638342 7486832646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14280 : Covered 7486832646 7491026950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14288 : Covered 7491026950 7495221254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part14296 : Covered 7495221254 7499415558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows14296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
