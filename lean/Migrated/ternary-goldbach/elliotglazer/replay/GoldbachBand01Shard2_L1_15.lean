import GoldbachBand01Common
import GoldbachBand01Shard2_L0_15
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_120 : Covered 12785017858 12789212162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_121 : Covered 12789212162 12793406466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_122 : Covered 12793406466 12797600770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_123 : Covered 12797600770 12801795074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_124 : Covered 12801795074 12805989378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_125 : Covered 12805989378 12810183682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_126 : Covered 12810183682 12814377986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_127 : Covered 12814377986 12818572290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
