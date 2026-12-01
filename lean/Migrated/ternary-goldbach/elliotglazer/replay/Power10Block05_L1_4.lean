import Power10Common
import Power10Block05_L0_4
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12256 : Covered 6425673734 6429868038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12264 : Covered 6429868038 6434062342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12272 : Covered 6434062342 6438256646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12280 : Covered 6438256646 6442450950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12288 : Covered 6442450950 6446645254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12296 : Covered 6446645254 6450839558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12304 : Covered 6450839558 6455033862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12312 : Covered 6455033862 6459228166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
