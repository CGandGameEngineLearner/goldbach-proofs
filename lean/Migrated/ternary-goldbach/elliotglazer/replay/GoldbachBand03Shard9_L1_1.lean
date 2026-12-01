import GoldbachBand03Common
import GoldbachBand03Shard9_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_8 : Covered 26810770434 26814964738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_9 : Covered 26814964738 26819159042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_10 : Covered 26819159042 26823353346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_11 : Covered 26823353346 26827547650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_12 : Covered 26827547650 26831741954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_13 : Covered 26831741954 26835936258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_14 : Covered 26835936258 26840130562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_15 : Covered 26840130562 26844324866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
