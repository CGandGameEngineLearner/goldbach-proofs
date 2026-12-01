import GoldbachBand05Common
import GoldbachBand05Shard15_L0_4
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_32 : Covered 54291850242 54296044546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_33 : Covered 54296044546 54300238850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_34 : Covered 54300238850 54304433154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_35 : Covered 54304433154 54308627458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_36 : Covered 54308627458 54312821762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_37 : Covered 54312821762 54317016066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_38 : Covered 54317016066 54321210370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_39 : Covered 54321210370 54325404674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
