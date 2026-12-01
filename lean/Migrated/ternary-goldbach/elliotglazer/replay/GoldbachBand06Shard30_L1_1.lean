import GoldbachBand06Common
import GoldbachBand06Shard30_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_8 : Covered 83719087106 83723281410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_9 : Covered 83723281410 83727475714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_10 : Covered 83727475714 83731670018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_11 : Covered 83731670018 83735864322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_12 : Covered 83735864322 83740058626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_13 : Covered 83740058626 83744252930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_14 : Covered 83744252930 83748447234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_15 : Covered 83748447234 83752641538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
