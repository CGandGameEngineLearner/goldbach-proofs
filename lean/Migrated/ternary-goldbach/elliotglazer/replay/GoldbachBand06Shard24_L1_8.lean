import GoldbachBand06Common
import GoldbachBand06Shard24_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_64 : Covered 80732742658 80736936962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_65 : Covered 80736936962 80741131266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_66 : Covered 80741131266 80745325570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_67 : Covered 80745325570 80749519874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_68 : Covered 80749519874 80753714178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_69 : Covered 80753714178 80757908482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_70 : Covered 80757908482 80762102786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_71 : Covered 80762102786 80766297090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
