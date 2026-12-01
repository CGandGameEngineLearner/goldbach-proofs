import GoldbachBand04Common
import GoldbachBand04Shard1_L0_12
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_96 : Covered 32548578306 32552772610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_97 : Covered 32552772610 32556966914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_97 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_98 : Covered 32556966914 32561161218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_99 : Covered 32561161218 32565355522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_100 : Covered 32565355522 32569549826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_101 : Covered 32569549826 32573744130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_102 : Covered 32573744130 32577938434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_103 : Covered 32577938434 32582132738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_103 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
