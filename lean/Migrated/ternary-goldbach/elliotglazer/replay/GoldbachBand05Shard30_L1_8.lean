import GoldbachBand05Common
import GoldbachBand05Shard30_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_64 : Covered 62479131650 62483325954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_65 : Covered 62483325954 62487520258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_66 : Covered 62487520258 62491714562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_67 : Covered 62491714562 62495908866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_68 : Covered 62495908866 62500103170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_69 : Covered 62500103170 62504297474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_70 : Covered 62504297474 62508491778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_71 : Covered 62508491778 62512686082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
