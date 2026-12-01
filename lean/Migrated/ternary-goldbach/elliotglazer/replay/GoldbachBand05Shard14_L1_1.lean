import GoldbachBand05Common
import GoldbachBand05Shard14_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_8 : Covered 53654316034 53658510338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_9 : Covered 53658510338 53662704642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_10 : Covered 53662704642 53666898946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_11 : Covered 53666898946 53671093250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_12 : Covered 53671093250 53675287554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_13 : Covered 53675287554 53679481858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_14 : Covered 53679481858 53683676162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_15 : Covered 53683676162 53687870466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
