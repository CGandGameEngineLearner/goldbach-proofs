import Power10Common
import Power10Block06_L0_29
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part16256 : Covered 8522825734 8527020038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16264 : Covered 8527020038 8531214342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16272 : Covered 8531214342 8535408646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16280 : Covered 8535408646 8539602950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16288 : Covered 8539602950 8543797254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16296 : Covered 8543797254 8547991558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16304 : Covered 8547991558 8552185862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part16312 : Covered 8552185862 8556380166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows16312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
