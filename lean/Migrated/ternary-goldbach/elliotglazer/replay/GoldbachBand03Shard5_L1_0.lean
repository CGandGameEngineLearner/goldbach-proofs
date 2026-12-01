import GoldbachBand03Common
import GoldbachBand03Shard5_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_0 : Covered 24629732354 24633926658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_1 : Covered 24633926658 24638120962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_2 : Covered 24638120962 24642315266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_3 : Covered 24642315266 24646509570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_4 : Covered 24646509570 24650703874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_5 : Covered 24650703874 24654898178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_6 : Covered 24654898178 24659092482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_7 : Covered 24659092482 24663286786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
