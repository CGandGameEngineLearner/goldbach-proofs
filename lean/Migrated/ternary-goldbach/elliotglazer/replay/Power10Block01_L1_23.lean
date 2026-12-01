import Power10Common
import Power10Block01_L0_23
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part3872 : Covered 2030043142 2034237446 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3872
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3880 : Covered 2034237446 2038431750 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3880
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3888 : Covered 2038431750 2042626054 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3888
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3896 : Covered 2042626054 2046820358 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3896
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3904 : Covered 2046820358 2051014662 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3904
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3912 : Covered 2051014662 2055208966 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3912
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3920 : Covered 2055208966 2059403270 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3920
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part3928 : Covered 2059403270 2063597574 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows3928
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
