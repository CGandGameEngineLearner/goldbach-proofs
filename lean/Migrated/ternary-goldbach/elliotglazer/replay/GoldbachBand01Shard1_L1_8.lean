import GoldbachBand01Common
import GoldbachBand01Shard1_L0_8
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_64 : Covered 12013265922 12017460226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_65 : Covered 12017460226 12021654530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_66 : Covered 12021654530 12025848834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_67 : Covered 12025848834 12030043138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_68 : Covered 12030043138 12034237442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_69 : Covered 12034237442 12038431746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_70 : Covered 12038431746 12042626050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_71 : Covered 12042626050 12046820354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
