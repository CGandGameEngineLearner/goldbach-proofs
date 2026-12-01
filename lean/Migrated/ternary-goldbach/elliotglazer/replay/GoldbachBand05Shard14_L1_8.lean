import GoldbachBand05Common
import GoldbachBand05Shard14_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr14_64 : Covered 53889197058 53893391362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_65 : Covered 53893391362 53897585666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_66 : Covered 53897585666 53901779970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_67 : Covered 53901779970 53905974274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_68 : Covered 53905974274 53910168578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_69 : Covered 53910168578 53914362882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_70 : Covered 53914362882 53918557186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr14_71 : Covered 53918557186 53922751490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r14_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
