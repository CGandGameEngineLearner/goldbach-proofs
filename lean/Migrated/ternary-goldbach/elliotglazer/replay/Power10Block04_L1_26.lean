import Power10Common
import Power10Block04_L0_26
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part11264 : Covered 5905580038 5909774342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11272 : Covered 5909774342 5913968646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11280 : Covered 5913968646 5918162950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11288 : Covered 5918162950 5922357254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11296 : Covered 5922357254 5926551558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11304 : Covered 5926551558 5930745862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11312 : Covered 5930745862 5934940166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part11320 : Covered 5934940166 5939134470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows11320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
