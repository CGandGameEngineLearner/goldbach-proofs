import GoldbachBand05Common
import GoldbachBand05Shard5_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_8 : Covered 48822477826 48826672130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_9 : Covered 48826672130 48830866434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_10 : Covered 48830866434 48835060738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_11 : Covered 48835060738 48839255042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_12 : Covered 48839255042 48843449346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_13 : Covered 48843449346 48847643650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_14 : Covered 48847643650 48851837954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_15 : Covered 48851837954 48856032258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
