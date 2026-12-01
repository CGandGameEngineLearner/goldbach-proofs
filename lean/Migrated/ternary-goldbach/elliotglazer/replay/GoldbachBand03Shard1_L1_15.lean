import GoldbachBand03Common
import GoldbachBand03Shard1_L0_15
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_120 : Covered 22985565186 22989759490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_121 : Covered 22989759490 22993953794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_122 : Covered 22993953794 22998148098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_123 : Covered 22998148098 23002342402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_124 : Covered 23002342402 23006536706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_125 : Covered 23006536706 23010731010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_126 : Covered 23010731010 23014925314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_127 : Covered 23014925314 23019119618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
