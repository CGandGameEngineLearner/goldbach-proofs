import GoldbachBand05Common
import GoldbachBand05Shard24_L0_12
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_96 : Covered 59392123906 59396318210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_97 : Covered 59396318210 59400512514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_97 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_98 : Covered 59400512514 59404706818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_99 : Covered 59404706818 59408901122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_100 : Covered 59408901122 59413095426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_101 : Covered 59413095426 59417289730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_102 : Covered 59417289730 59421484034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_103 : Covered 59421484034 59425678338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_103 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
