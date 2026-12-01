import GoldbachBand05Common
import GoldbachBand05Shard15_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_64 : Covered 54426067970 54430262274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_65 : Covered 54430262274 54434456578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_66 : Covered 54434456578 54438650882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_67 : Covered 54438650882 54442845186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_68 : Covered 54442845186 54447039490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_69 : Covered 54447039490 54451233794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_70 : Covered 54451233794 54455428098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_71 : Covered 54455428098 54459622402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
