import GoldbachBand06Common
import GoldbachBand06Shard50_L0_15
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr50_120 : Covered 94926267394 94930461698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_121 : Covered 94930461698 94934656002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_122 : Covered 94934656002 94938850306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_123 : Covered 94938850306 94943044610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_124 : Covered 94943044610 94947238914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_125 : Covered 94947238914 94951433218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_126 : Covered 94951433218 94955627522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_127 : Covered 94955627522 94959821826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
