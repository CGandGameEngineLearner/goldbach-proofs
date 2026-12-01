import GoldbachBand05Common
import GoldbachBand05Shard1_L0_15
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_120 : Covered 47144756226 47148950530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_121 : Covered 47148950530 47153144834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_122 : Covered 47153144834 47157339138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_123 : Covered 47157339138 47161533442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_124 : Covered 47161533442 47165727746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_125 : Covered 47165727746 47169922050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_126 : Covered 47169922050 47174116354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_127 : Covered 47174116354 47178310658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
