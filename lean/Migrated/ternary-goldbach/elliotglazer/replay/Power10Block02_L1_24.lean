import Power10Common
import Power10Block02_L0_24
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6336 : Covered 3321888774 3326083078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6344 : Covered 3326083078 3330277382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6352 : Covered 3330277382 3334471686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6360 : Covered 3334471686 3338665990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6368 : Covered 3338665990 3342860294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6376 : Covered 3342860294 3347054598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6384 : Covered 3347054598 3351248902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6392 : Covered 3351248902 3355443206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
