import Power10Common
import Power10Block00_L0_36
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2304 : Covered 1207959558 1212153862 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2304
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2312 : Covered 1212153862 1216348166 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2312
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2320 : Covered 1216348166 1220542470 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2320
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2328 : Covered 1220542470 1224736774 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2328
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2336 : Covered 1224736774 1228931078 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2336
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2344 : Covered 1228931078 1233125382 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2344
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2352 : Covered 1233125382 1237319686 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2352
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2360 : Covered 1237319686 1241513990 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2360
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
