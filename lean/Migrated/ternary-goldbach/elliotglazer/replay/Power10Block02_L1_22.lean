import Power10Common
import Power10Block02_L0_22
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part6208 : Covered 3254779910 3258974214 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6216 : Covered 3258974214 3263168518 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6216
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6224 : Covered 3263168518 3267362822 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6224
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6232 : Covered 3267362822 3271557126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6240 : Covered 3271557126 3275751430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6248 : Covered 3275751430 3279945734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6256 : Covered 3279945734 3284140038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part6264 : Covered 3284140038 3288334342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows6264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
