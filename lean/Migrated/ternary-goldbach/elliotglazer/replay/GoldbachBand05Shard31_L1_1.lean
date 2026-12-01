import GoldbachBand05Common
import GoldbachBand05Shard31_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_8 : Covered 62781121538 62785315842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_9 : Covered 62785315842 62789510146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_10 : Covered 62789510146 62793704450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_11 : Covered 62793704450 62797898754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_12 : Covered 62797898754 62802093058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_13 : Covered 62802093058 62806287362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_14 : Covered 62806287362 62810481666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_15 : Covered 62810481666 62814675970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
