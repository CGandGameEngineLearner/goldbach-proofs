import GoldbachBand05Common
import GoldbachBand05Shard2_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_16 : Covered 47245419522 47249613826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_17 : Covered 47249613826 47253808130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_18 : Covered 47253808130 47258002434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_19 : Covered 47258002434 47262196738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_20 : Covered 47262196738 47266391042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_21 : Covered 47266391042 47270585346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_22 : Covered 47270585346 47274779650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_23 : Covered 47274779650 47278973954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
