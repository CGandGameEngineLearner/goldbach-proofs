import GoldbachBand05Common
import GoldbachBand05Shard5_L0_15
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_120 : Covered 49292239874 49296434178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_121 : Covered 49296434178 49300628482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_122 : Covered 49300628482 49304822786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_123 : Covered 49304822786 49309017090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_124 : Covered 49309017090 49313211394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_125 : Covered 49313211394 49317405698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_126 : Covered 49317405698 49321600002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_127 : Covered 49321600002 49325794306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
