import GoldbachBand03Common
import GoldbachBand03Shard12_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_0 : Covered 28387828738 28392023042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_1 : Covered 28392023042 28396217346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_2 : Covered 28396217346 28400411650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_3 : Covered 28400411650 28404605954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_4 : Covered 28404605954 28408800258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_5 : Covered 28408800258 28412994562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_6 : Covered 28412994562 28417188866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_7 : Covered 28417188866 28421383170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
