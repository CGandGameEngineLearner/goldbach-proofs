import GoldbachBand04Common
import GoldbachBand04Shard24_L0_12
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_96 : Covered 44896609282 44900803586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_97 : Covered 44900803586 44904997890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_97 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_98 : Covered 44904997890 44909192194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_99 : Covered 44909192194 44913386498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_100 : Covered 44913386498 44917580802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_101 : Covered 44917580802 44921775106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_102 : Covered 44921775106 44925969410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_103 : Covered 44925969410 44930163714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_103 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
