import GoldbachBand04Common
import GoldbachBand04Shard21_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr21_0 : Covered 42883343362 42887537666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_1 : Covered 42887537666 42891731970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_2 : Covered 42891731970 42895926274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_3 : Covered 42895926274 42900120578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_4 : Covered 42900120578 42904314882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_5 : Covered 42904314882 42908509186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_6 : Covered 42908509186 42912703490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr21_7 : Covered 42912703490 42916897794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r21_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
