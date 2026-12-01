import GoldbachBand06Common
import GoldbachBand06Shard18_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_8 : Covered 77276636162 77280830466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_9 : Covered 77280830466 77285024770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_10 : Covered 77285024770 77289219074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_11 : Covered 77289219074 77293413378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_12 : Covered 77293413378 77297607682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_13 : Covered 77297607682 77301801986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_14 : Covered 77301801986 77305996290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_15 : Covered 77305996290 77310190594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
