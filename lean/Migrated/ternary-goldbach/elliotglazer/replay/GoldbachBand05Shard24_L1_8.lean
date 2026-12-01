import GoldbachBand05Common
import GoldbachBand05Shard24_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_64 : Covered 59257906178 59262100482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_65 : Covered 59262100482 59266294786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_66 : Covered 59266294786 59270489090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_67 : Covered 59270489090 59274683394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_68 : Covered 59274683394 59278877698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_69 : Covered 59278877698 59283072002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_70 : Covered 59283072002 59287266306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_71 : Covered 59287266306 59291460610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
