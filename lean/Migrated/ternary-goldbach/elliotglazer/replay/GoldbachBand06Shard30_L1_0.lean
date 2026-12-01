import GoldbachBand06Common
import GoldbachBand06Shard30_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_0 : Covered 83685532674 83689726978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_1 : Covered 83689726978 83693921282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_2 : Covered 83693921282 83698115586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_3 : Covered 83698115586 83702309890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_4 : Covered 83702309890 83706504194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_5 : Covered 83706504194 83710698498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_6 : Covered 83710698498 83714892802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_7 : Covered 83714892802 83719087106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
