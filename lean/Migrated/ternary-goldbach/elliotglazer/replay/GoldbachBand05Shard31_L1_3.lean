import GoldbachBand05Common
import GoldbachBand05Shard31_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr31_24 : Covered 62848230402 62852424706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_25 : Covered 62852424706 62856619010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_26 : Covered 62856619010 62860813314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_27 : Covered 62860813314 62865007618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_28 : Covered 62865007618 62869201922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_29 : Covered 62869201922 62873396226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_30 : Covered 62873396226 62877590530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr31_31 : Covered 62877590530 62881784834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r31_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
