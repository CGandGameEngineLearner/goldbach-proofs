import Power10Common
import Power10Block00_L0_35
namespace SmallGoldbach.Power10
open PrimeCoverage SmallGoldbach
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem part2240 : Covered 1174405126 1178599430 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2240
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2248 : Covered 1178599430 1182793734 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2248
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2256 : Covered 1182793734 1186988038 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2256
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2264 : Covered 1186988038 1191182342 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2264
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2272 : Covered 1191182342 1195376646 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2272
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2280 : Covered 1195376646 1199570950 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2280
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2288 : Covered 1199570950 1203765254 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2288
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem part2296 : Covered 1203765254 1207959558 :=
  checked_interval (halo := 3200) certifiedSource fac_eq rows2296
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.Power10
