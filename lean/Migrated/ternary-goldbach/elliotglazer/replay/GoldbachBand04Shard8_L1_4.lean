import GoldbachBand04Common
import GoldbachBand04Shard8_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr8_32 : Covered 36038239234 36042433538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_33 : Covered 36042433538 36046627842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_34 : Covered 36046627842 36050822146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_35 : Covered 36050822146 36055016450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_36 : Covered 36055016450 36059210754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_37 : Covered 36059210754 36063405058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_38 : Covered 36063405058 36067599362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr8_39 : Covered 36067599362 36071793666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r8_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
