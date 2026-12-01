import GoldbachBand04Common
import GoldbachBand04Shard9_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_0 : Covered 36440892418 36445086722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_1 : Covered 36445086722 36449281026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_2 : Covered 36449281026 36453475330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_3 : Covered 36453475330 36457669634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_4 : Covered 36457669634 36461863938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_5 : Covered 36461863938 36466058242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_6 : Covered 36466058242 36470252546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_7 : Covered 36470252546 36474446850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
