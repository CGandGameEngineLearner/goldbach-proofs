import GoldbachBand05Common
import GoldbachBand05Shard14_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_16 : Covered 53687870466 53692064770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_17 : Covered 53692064770 53696259074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_18 : Covered 53696259074 53700453378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_19 : Covered 53700453378 53704647682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_20 : Covered 53704647682 53708841986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_21 : Covered 53708841986 53713036290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_22 : Covered 53713036290 53717230594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_23 : Covered 53717230594 53721424898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
