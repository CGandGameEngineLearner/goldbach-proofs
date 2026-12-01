import GoldbachBand03Common
import GoldbachBand03Shard5_L0_15
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_120 : Covered 25133048834 25137243138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_121 : Covered 25137243138 25141437442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_122 : Covered 25141437442 25145631746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_123 : Covered 25145631746 25149826050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_124 : Covered 25149826050 25154020354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_125 : Covered 25154020354 25158214658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_126 : Covered 25158214658 25162408962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_127 : Covered 25162408962 25166603266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
