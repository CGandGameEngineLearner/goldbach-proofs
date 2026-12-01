import GoldbachBand03Common
import GoldbachBand03Shard4_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_0 : Covered 24092861442 24097055746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_1 : Covered 24097055746 24101250050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_2 : Covered 24101250050 24105444354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_3 : Covered 24105444354 24109638658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_4 : Covered 24109638658 24113832962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_5 : Covered 24113832962 24118027266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_6 : Covered 24118027266 24122221570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_7 : Covered 24122221570 24126415874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
