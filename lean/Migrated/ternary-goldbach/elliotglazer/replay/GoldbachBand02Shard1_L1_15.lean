import GoldbachBand02Common
import GoldbachBand02Shard1_L0_15
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_120 : Covered 16543114242 16547308546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_121 : Covered 16547308546 16551502850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_122 : Covered 16551502850 16555697154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_123 : Covered 16555697154 16559891458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_124 : Covered 16559891458 16564085762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_125 : Covered 16564085762 16568280066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_126 : Covered 16568280066 16572474370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_127 : Covered 16572474370 16576668674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
