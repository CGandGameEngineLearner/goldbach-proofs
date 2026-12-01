import GoldbachBand05Common
import GoldbachBand05Shard6_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_0 : Covered 49325794306 49329988610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_1 : Covered 49329988610 49334182914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_2 : Covered 49334182914 49338377218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_3 : Covered 49338377218 49342571522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_4 : Covered 49342571522 49346765826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_5 : Covered 49346765826 49350960130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_6 : Covered 49350960130 49355154434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_7 : Covered 49355154434 49359348738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
