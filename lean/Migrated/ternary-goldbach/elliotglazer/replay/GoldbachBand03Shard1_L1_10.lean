import GoldbachBand03Common
import GoldbachBand03Shard1_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_80 : Covered 22817793026 22821987330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_81 : Covered 22821987330 22826181634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_82 : Covered 22826181634 22830375938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_83 : Covered 22830375938 22834570242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_84 : Covered 22834570242 22838764546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_85 : Covered 22838764546 22842958850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_86 : Covered 22842958850 22847153154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_87 : Covered 22847153154 22851347458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
