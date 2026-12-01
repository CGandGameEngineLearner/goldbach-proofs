import GoldbachBand03Common
import GoldbachBand03Shard10_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_0 : Covered 27314086914 27318281218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_1 : Covered 27318281218 27322475522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_2 : Covered 27322475522 27326669826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_3 : Covered 27326669826 27330864130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_4 : Covered 27330864130 27335058434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_5 : Covered 27335058434 27339252738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_6 : Covered 27339252738 27343447042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_7 : Covered 27343447042 27347641346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
