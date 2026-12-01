import GoldbachBand05Common
import GoldbachBand05Shard9_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_16 : Covered 51003515906 51007710210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_17 : Covered 51007710210 51011904514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_18 : Covered 51011904514 51016098818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_19 : Covered 51016098818 51020293122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_20 : Covered 51020293122 51024487426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_21 : Covered 51024487426 51028681730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_22 : Covered 51028681730 51032876034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_23 : Covered 51032876034 51037070338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
