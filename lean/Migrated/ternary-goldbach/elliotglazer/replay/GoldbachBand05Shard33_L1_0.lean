import GoldbachBand05Common
import GoldbachBand05Shard33_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr33_0 : Covered 63821308930 63825503234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_1 : Covered 63825503234 63829697538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_2 : Covered 63829697538 63833891842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_3 : Covered 63833891842 63838086146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_4 : Covered 63838086146 63842280450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_5 : Covered 63842280450 63846474754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_6 : Covered 63846474754 63850669058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_7 : Covered 63850669058 63854863362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
