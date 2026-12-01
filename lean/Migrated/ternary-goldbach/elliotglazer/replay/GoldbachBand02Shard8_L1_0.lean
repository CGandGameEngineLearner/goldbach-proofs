import GoldbachBand02Common
import GoldbachBand02Shard8_L0_0
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_0 : Covered 19797894146 19802088450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_1 : Covered 19802088450 19806282754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_2 : Covered 19806282754 19810477058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_3 : Covered 19810477058 19814671362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_4 : Covered 19814671362 19818865666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_5 : Covered 19818865666 19823059970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_6 : Covered 19823059970 19827254274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_7 : Covered 19827254274 19831448578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
