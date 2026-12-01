import Power10Common
import Power10Block01_L0_13
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3232 : Covered 1694498822 1698693126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3240 : Covered 1698693126 1702887430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3248 : Covered 1702887430 1707081734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3256 : Covered 1707081734 1711276038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3264 : Covered 1711276038 1715470342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3272 : Covered 1715470342 1719664646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3280 : Covered 1719664646 1723858950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3288 : Covered 1723858950 1728053254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
