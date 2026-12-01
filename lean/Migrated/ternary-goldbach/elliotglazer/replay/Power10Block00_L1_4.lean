import Power10Common
import Power10Block00_L0_4
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part256 : Covered 134217734 138412038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part264 : Covered 138412038 142606342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part272 : Covered 142606342 146800646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part280 : Covered 146800646 150994950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part288 : Covered 150994950 155189254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part296 : Covered 155189254 159383558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part304 : Covered 159383558 163577862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part312 : Covered 163577862 167772166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
