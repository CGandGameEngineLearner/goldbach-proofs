import GoldbachBand05Common
import GoldbachBand05Shard32_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_64 : Covered 63552873474 63557067778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_65 : Covered 63557067778 63561262082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_66 : Covered 63561262082 63565456386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_67 : Covered 63565456386 63569650690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_68 : Covered 63569650690 63573844994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_69 : Covered 63573844994 63578039298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_70 : Covered 63578039298 63582233602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_71 : Covered 63582233602 63586427906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
