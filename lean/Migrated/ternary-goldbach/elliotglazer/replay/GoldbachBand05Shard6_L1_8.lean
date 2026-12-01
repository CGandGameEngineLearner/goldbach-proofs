import GoldbachBand05Common
import GoldbachBand05Shard6_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_64 : Covered 49594229762 49598424066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_65 : Covered 49598424066 49602618370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_66 : Covered 49602618370 49606812674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_67 : Covered 49606812674 49611006978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_68 : Covered 49611006978 49615201282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_69 : Covered 49615201282 49619395586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_70 : Covered 49619395586 49623589890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_71 : Covered 49623589890 49627784194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
