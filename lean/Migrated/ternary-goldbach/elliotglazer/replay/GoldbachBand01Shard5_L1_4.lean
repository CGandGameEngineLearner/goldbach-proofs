import GoldbachBand01Common
import GoldbachBand01Shard5_L0_4
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_32 : Covered 14026531842 14030726146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_33 : Covered 14030726146 14034920450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_34 : Covered 14034920450 14039114754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_35 : Covered 14039114754 14043309058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_36 : Covered 14043309058 14047503362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_37 : Covered 14047503362 14051697666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_38 : Covered 14051697666 14055891970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_39 : Covered 14055891970 14060086274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
