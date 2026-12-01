import GoldbachBand06Common
import GoldbachBand06Shard45_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr45_64 : Covered 92007031810 92011226114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_65 : Covered 92011226114 92015420418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_66 : Covered 92015420418 92019614722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_67 : Covered 92019614722 92023809026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_68 : Covered 92023809026 92028003330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_69 : Covered 92028003330 92032197634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_70 : Covered 92032197634 92036391938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_71 : Covered 92036391938 92040586242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
