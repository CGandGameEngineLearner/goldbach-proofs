import GoldbachBand03Common
import GoldbachBand03Shard5_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_8 : Covered 24663286786 24667481090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_9 : Covered 24667481090 24671675394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_10 : Covered 24671675394 24675869698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_11 : Covered 24675869698 24680064002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_12 : Covered 24680064002 24684258306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_13 : Covered 24684258306 24688452610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_14 : Covered 24688452610 24692646914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_15 : Covered 24692646914 24696841218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
