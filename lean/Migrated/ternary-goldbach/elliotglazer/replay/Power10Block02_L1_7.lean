import Power10Common
import Power10Block02_L0_7
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5248 : Covered 2751463430 2755657734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5256 : Covered 2755657734 2759852038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5264 : Covered 2759852038 2764046342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5272 : Covered 2764046342 2768240646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5280 : Covered 2768240646 2772434950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5288 : Covered 2772434950 2776629254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5296 : Covered 2776629254 2780823558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5304 : Covered 2780823558 2785017862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
