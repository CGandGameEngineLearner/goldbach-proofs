import GoldbachBand04Common
import GoldbachBand04Shard5_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_8 : Covered 34326963202 34331157506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_9 : Covered 34331157506 34335351810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_10 : Covered 34335351810 34339546114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_11 : Covered 34339546114 34343740418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_12 : Covered 34343740418 34347934722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_13 : Covered 34347934722 34352129026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_14 : Covered 34352129026 34356323330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_15 : Covered 34356323330 34360517634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
