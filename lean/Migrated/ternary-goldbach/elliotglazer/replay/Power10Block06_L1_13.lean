import Power10Common
import Power10Block06_L0_13
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part15232 : Covered 7985954822 7990149126 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15232
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15240 : Covered 7990149126 7994343430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15248 : Covered 7994343430 7998537734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15256 : Covered 7998537734 8002732038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15264 : Covered 8002732038 8006926342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15272 : Covered 8006926342 8011120646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15280 : Covered 8011120646 8015314950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part15288 : Covered 8015314950 8019509254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows15288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
