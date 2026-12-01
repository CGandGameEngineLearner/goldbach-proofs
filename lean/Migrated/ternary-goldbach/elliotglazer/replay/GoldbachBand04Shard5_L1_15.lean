import GoldbachBand04Common
import GoldbachBand04Shard5_L0_15
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_120 : Covered 34796725250 34800919554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_121 : Covered 34800919554 34805113858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_122 : Covered 34805113858 34809308162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_123 : Covered 34809308162 34813502466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_124 : Covered 34813502466 34817696770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_125 : Covered 34817696770 34821891074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_126 : Covered 34821891074 34826085378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_127 : Covered 34826085378 34830279682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
