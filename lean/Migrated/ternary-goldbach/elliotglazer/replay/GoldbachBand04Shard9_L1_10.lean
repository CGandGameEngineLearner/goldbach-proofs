import GoldbachBand04Common
import GoldbachBand04Shard9_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_80 : Covered 36776436738 36780631042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_81 : Covered 36780631042 36784825346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_82 : Covered 36784825346 36789019650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_83 : Covered 36789019650 36793213954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_84 : Covered 36793213954 36797408258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_85 : Covered 36797408258 36801602562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_86 : Covered 36801602562 36805796866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_87 : Covered 36805796866 36809991170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
