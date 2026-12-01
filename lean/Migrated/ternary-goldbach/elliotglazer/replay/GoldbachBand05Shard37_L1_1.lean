import GoldbachBand05Common
import GoldbachBand05Shard37_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr37_8 : Covered 66002347010 66006541314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r37_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr37_9 : Covered 66006541314 66010735618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r37_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr37_10 : Covered 66010735618 66014929922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r37_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr37_11 : Covered 66014929922 66019124226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r37_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr37_12 : Covered 66019124226 66023318530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r37_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr37_13 : Covered 66023318530 66027512834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r37_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr37_14 : Covered 66027512834 66031707138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r37_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr37_15 : Covered 66031707138 66035901442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r37_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
