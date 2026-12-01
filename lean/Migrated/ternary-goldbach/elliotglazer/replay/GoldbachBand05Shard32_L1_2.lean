import GoldbachBand05Common
import GoldbachBand05Shard32_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_16 : Covered 63351546882 63355741186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_17 : Covered 63355741186 63359935490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_18 : Covered 63359935490 63364129794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_19 : Covered 63364129794 63368324098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_20 : Covered 63368324098 63372518402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_21 : Covered 63372518402 63376712706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_22 : Covered 63376712706 63380907010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_23 : Covered 63380907010 63385101314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
