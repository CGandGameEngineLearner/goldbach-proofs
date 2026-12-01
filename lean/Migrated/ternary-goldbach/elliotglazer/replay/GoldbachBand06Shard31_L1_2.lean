import GoldbachBand06Common
import GoldbachBand06Shard31_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_16 : Covered 84289512450 84293706754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_17 : Covered 84293706754 84297901058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_18 : Covered 84297901058 84302095362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_19 : Covered 84302095362 84306289666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_20 : Covered 84306289666 84310483970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_21 : Covered 84310483970 84314678274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_22 : Covered 84314678274 84318872578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_23 : Covered 84318872578 84323066882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
