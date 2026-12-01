import GoldbachBand06Common
import GoldbachBand06Shard50_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr50_0 : Covered 94422950914 94427145218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_1 : Covered 94427145218 94431339522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_2 : Covered 94431339522 94435533826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_3 : Covered 94435533826 94439728130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_4 : Covered 94439728130 94443922434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_5 : Covered 94443922434 94448116738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_6 : Covered 94448116738 94452311042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_7 : Covered 94452311042 94456505346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
