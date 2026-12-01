import GoldbachBand05Common
import GoldbachBand05Shard4_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_8 : Covered 48285606914 48289801218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_9 : Covered 48289801218 48293995522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_10 : Covered 48293995522 48298189826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_11 : Covered 48298189826 48302384130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_12 : Covered 48302384130 48306578434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_13 : Covered 48306578434 48310772738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_14 : Covered 48310772738 48314967042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_15 : Covered 48314967042 48319161346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
