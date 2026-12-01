import GoldbachBand06Common
import GoldbachBand06Shard6_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_64 : Covered 71069066242 71073260546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_65 : Covered 71073260546 71077454850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_66 : Covered 71077454850 71081649154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_67 : Covered 71081649154 71085843458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_68 : Covered 71085843458 71090037762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_69 : Covered 71090037762 71094232066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_70 : Covered 71094232066 71098426370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_71 : Covered 71098426370 71102620674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
