import GoldbachBand05Common
import GoldbachBand05Shard14_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_24 : Covered 53721424898 53725619202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_25 : Covered 53725619202 53729813506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_26 : Covered 53729813506 53734007810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_27 : Covered 53734007810 53738202114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_28 : Covered 53738202114 53742396418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_29 : Covered 53742396418 53746590722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_30 : Covered 53746590722 53750785026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_31 : Covered 53750785026 53754979330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
