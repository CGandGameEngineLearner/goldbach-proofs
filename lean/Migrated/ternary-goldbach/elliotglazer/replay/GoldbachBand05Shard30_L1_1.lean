import GoldbachBand05Common
import GoldbachBand05Shard30_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_8 : Covered 62244250626 62248444930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_9 : Covered 62248444930 62252639234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_10 : Covered 62252639234 62256833538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_11 : Covered 62256833538 62261027842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_12 : Covered 62261027842 62265222146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_13 : Covered 62265222146 62269416450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_14 : Covered 62269416450 62273610754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_15 : Covered 62273610754 62277805058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
