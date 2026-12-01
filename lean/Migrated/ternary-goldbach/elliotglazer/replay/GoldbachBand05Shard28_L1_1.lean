import GoldbachBand05Common
import GoldbachBand05Shard28_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr28_8 : Covered 61170508802 61174703106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_9 : Covered 61174703106 61178897410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_10 : Covered 61178897410 61183091714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_11 : Covered 61183091714 61187286018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_12 : Covered 61187286018 61191480322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_13 : Covered 61191480322 61195674626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_14 : Covered 61195674626 61199868930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_15 : Covered 61199868930 61204063234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
