import GoldbachBand06Common
import GoldbachBand06Shard50_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr50_8 : Covered 94456505346 94460699650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_9 : Covered 94460699650 94464893954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_10 : Covered 94464893954 94469088258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_11 : Covered 94469088258 94473282562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_12 : Covered 94473282562 94477476866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_13 : Covered 94477476866 94481671170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_14 : Covered 94481671170 94485865474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_15 : Covered 94485865474 94490059778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
