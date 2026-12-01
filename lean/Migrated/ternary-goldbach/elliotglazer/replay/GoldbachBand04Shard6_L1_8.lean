import GoldbachBand04Common
import GoldbachBand04Shard6_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_64 : Covered 35098715138 35102909442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_65 : Covered 35102909442 35107103746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_66 : Covered 35107103746 35111298050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_67 : Covered 35111298050 35115492354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_68 : Covered 35115492354 35119686658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_69 : Covered 35119686658 35123880962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_70 : Covered 35123880962 35128075266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_71 : Covered 35128075266 35132269570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
