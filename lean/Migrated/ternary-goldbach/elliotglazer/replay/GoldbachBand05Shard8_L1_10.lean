import GoldbachBand05Common
import GoldbachBand05Shard8_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_80 : Covered 50735080450 50739274754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_81 : Covered 50739274754 50743469058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_82 : Covered 50743469058 50747663362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_83 : Covered 50747663362 50751857666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_84 : Covered 50751857666 50756051970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_85 : Covered 50756051970 50760246274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_86 : Covered 50760246274 50764440578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_87 : Covered 50764440578 50768634882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
