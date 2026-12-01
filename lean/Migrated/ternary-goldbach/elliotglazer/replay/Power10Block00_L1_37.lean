import Power10Common
import Power10Block00_L0_37
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2368 : Covered 1241513990 1245708294 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2368
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2376 : Covered 1245708294 1249902598 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2384 : Covered 1249902598 1254096902 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2384
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2392 : Covered 1254096902 1258291206 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2392
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end SmallGoldbach.Power10
