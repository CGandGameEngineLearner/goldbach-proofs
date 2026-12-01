import Power10Common
import Power10Block03_L0_2
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7328 : Covered 3841982470 3846176774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7336 : Covered 3846176774 3850371078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7344 : Covered 3850371078 3854565382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7352 : Covered 3854565382 3858759686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7360 : Covered 3858759686 3862953990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7368 : Covered 3862953990 3867148294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7376 : Covered 3867148294 3871342598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7384 : Covered 3871342598 3875536902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
