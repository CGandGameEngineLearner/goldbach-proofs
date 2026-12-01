import GoldbachBand05Common
import GoldbachBand05Shard31_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_32 : Covered 62881784834 62885979138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_33 : Covered 62885979138 62890173442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_34 : Covered 62890173442 62894367746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_35 : Covered 62894367746 62898562050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_36 : Covered 62898562050 62902756354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_37 : Covered 62902756354 62906950658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_38 : Covered 62906950658 62911144962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_39 : Covered 62911144962 62915339266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
