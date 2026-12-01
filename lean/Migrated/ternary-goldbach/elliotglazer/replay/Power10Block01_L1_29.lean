import Power10Common
import Power10Block01_L0_29
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part4256 : Covered 2231369734 2235564038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4264 : Covered 2235564038 2239758342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4272 : Covered 2239758342 2243952646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4280 : Covered 2243952646 2248146950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4288 : Covered 2248146950 2252341254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4296 : Covered 2252341254 2256535558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4304 : Covered 2256535558 2260729862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part4312 : Covered 2260729862 2264924166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows4312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
