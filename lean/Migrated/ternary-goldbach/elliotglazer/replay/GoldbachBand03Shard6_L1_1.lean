import GoldbachBand03Common
import GoldbachBand03Shard6_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_8 : Covered 25200157698 25204352002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_9 : Covered 25204352002 25208546306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_10 : Covered 25208546306 25212740610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_11 : Covered 25212740610 25216934914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_12 : Covered 25216934914 25221129218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_13 : Covered 25221129218 25225323522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_14 : Covered 25225323522 25229517826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_15 : Covered 25229517826 25233712130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
