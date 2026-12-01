import GoldbachBand05Common
import GoldbachBand05Shard1_L0_12
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_96 : Covered 47044092930 47048287234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_97 : Covered 47048287234 47052481538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_97 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_98 : Covered 47052481538 47056675842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_99 : Covered 47056675842 47060870146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_100 : Covered 47060870146 47065064450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_101 : Covered 47065064450 47069258754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_102 : Covered 47069258754 47073453058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_103 : Covered 47073453058 47077647362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_103 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
