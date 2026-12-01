import GoldbachBand02Common
import GoldbachBand02Shard1_L0_2
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_16 : Covered 16106906626 16111100930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_17 : Covered 16111100930 16115295234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_18 : Covered 16115295234 16119489538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_19 : Covered 16119489538 16123683842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_20 : Covered 16123683842 16127878146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_21 : Covered 16127878146 16132072450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_22 : Covered 16132072450 16136266754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_23 : Covered 16136266754 16140461058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
