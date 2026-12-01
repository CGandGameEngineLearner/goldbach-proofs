import Power10Common
import Power10Block03_L0_1
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part7264 : Covered 3808428038 3812622342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7272 : Covered 3812622342 3816816646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7280 : Covered 3816816646 3821010950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7288 : Covered 3821010950 3825205254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7296 : Covered 3825205254 3829399558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7304 : Covered 3829399558 3833593862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7312 : Covered 3833593862 3837788166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part7320 : Covered 3837788166 3841982470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows7320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
