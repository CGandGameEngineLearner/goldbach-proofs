import GoldbachBand05Common
import GoldbachBand05Shard32_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_8 : Covered 63317992450 63322186754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_9 : Covered 63322186754 63326381058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_10 : Covered 63326381058 63330575362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_11 : Covered 63330575362 63334769666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_12 : Covered 63334769666 63338963970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_13 : Covered 63338963970 63343158274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_14 : Covered 63343158274 63347352578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_15 : Covered 63347352578 63351546882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
