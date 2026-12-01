import GoldbachBand04Common
import GoldbachBand04Shard9_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_64 : Covered 36709327874 36713522178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_65 : Covered 36713522178 36717716482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_66 : Covered 36717716482 36721910786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_67 : Covered 36721910786 36726105090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_68 : Covered 36726105090 36730299394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_69 : Covered 36730299394 36734493698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_70 : Covered 36734493698 36738688002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_71 : Covered 36738688002 36742882306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
