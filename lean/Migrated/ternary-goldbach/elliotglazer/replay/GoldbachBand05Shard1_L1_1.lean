import GoldbachBand05Common
import GoldbachBand05Shard1_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_8 : Covered 46674994178 46679188482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_9 : Covered 46679188482 46683382786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_10 : Covered 46683382786 46687577090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_11 : Covered 46687577090 46691771394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_12 : Covered 46691771394 46695965698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_13 : Covered 46695965698 46700160002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_14 : Covered 46700160002 46704354306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_15 : Covered 46704354306 46708548610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
