import GoldbachBand05Common
import GoldbachBand05Shard7_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_0 : Covered 49862665218 49866859522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_1 : Covered 49866859522 49871053826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_2 : Covered 49871053826 49875248130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_3 : Covered 49875248130 49879442434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_4 : Covered 49879442434 49883636738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_5 : Covered 49883636738 49887831042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_6 : Covered 49887831042 49892025346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_7 : Covered 49892025346 49896219650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
