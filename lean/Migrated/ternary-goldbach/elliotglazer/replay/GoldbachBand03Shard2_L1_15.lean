import GoldbachBand03Common
import GoldbachBand03Shard2_L0_15
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_120 : Covered 23522436098 23526630402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_121 : Covered 23526630402 23530824706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_122 : Covered 23530824706 23535019010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_123 : Covered 23535019010 23539213314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_124 : Covered 23539213314 23543407618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_125 : Covered 23543407618 23547601922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_126 : Covered 23547601922 23551796226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_127 : Covered 23551796226 23555990530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
