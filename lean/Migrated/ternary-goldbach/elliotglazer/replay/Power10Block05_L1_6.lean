import Power10Common
import Power10Block05_L0_6
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part12384 : Covered 6492782598 6496976902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12392 : Covered 6496976902 6501171206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12400 : Covered 6501171206 6505365510 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12400
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12408 : Covered 6505365510 6509559814 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12408
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12416 : Covered 6509559814 6513754118 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12416
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12424 : Covered 6513754118 6517948422 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12424
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12432 : Covered 6517948422 6522142726 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12432
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part12440 : Covered 6522142726 6526337030 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows12440
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
