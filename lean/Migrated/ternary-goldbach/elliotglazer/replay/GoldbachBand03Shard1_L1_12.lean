import GoldbachBand03Common
import GoldbachBand03Shard1_L0_12
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_96 : Covered 22884901890 22889096194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_97 : Covered 22889096194 22893290498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_97 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_98 : Covered 22893290498 22897484802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_99 : Covered 22897484802 22901679106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_100 : Covered 22901679106 22905873410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_101 : Covered 22905873410 22910067714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_102 : Covered 22910067714 22914262018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_103 : Covered 22914262018 22918456322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_103 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
