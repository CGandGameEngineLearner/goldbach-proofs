import GoldbachBand03Common
import GoldbachBand03Shard9_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_64 : Covered 27045651458 27049845762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_65 : Covered 27049845762 27054040066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_66 : Covered 27054040066 27058234370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_67 : Covered 27058234370 27062428674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_68 : Covered 27062428674 27066622978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_69 : Covered 27066622978 27070817282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_70 : Covered 27070817282 27075011586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_71 : Covered 27075011586 27079205890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
