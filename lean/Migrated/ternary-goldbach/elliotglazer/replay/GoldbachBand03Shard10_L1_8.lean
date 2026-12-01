import GoldbachBand03Common
import GoldbachBand03Shard10_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_64 : Covered 27582522370 27586716674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_65 : Covered 27586716674 27590910978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_66 : Covered 27590910978 27595105282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_67 : Covered 27595105282 27599299586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_68 : Covered 27599299586 27603493890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_69 : Covered 27603493890 27607688194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_70 : Covered 27607688194 27611882498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_71 : Covered 27611882498 27616076802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
