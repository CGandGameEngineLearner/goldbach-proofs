import Power10Common
import Power10Block02_L0_8
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part5312 : Covered 2785017862 2789212166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5320 : Covered 2789212166 2793406470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5328 : Covered 2793406470 2797600774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5336 : Covered 2797600774 2801795078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5344 : Covered 2801795078 2805989382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5352 : Covered 2805989382 2810183686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5360 : Covered 2810183686 2814377990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part5368 : Covered 2814377990 2818572294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows5368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
