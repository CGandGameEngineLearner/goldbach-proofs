import GoldbachBand01Common
import GoldbachBand01Shard5_L0_0
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_0 : Covered 13892314114 13896508418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_1 : Covered 13896508418 13900702722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_2 : Covered 13900702722 13904897026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_3 : Covered 13904897026 13909091330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_4 : Covered 13909091330 13913285634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_5 : Covered 13913285634 13917479938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_6 : Covered 13917479938 13921674242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_7 : Covered 13921674242 13925868546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
