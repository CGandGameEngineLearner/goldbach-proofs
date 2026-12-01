import GoldbachBand03Common
import GoldbachBand03Shard0_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr0_64 : Covered 22213813250 22218007554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_65 : Covered 22218007554 22222201858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_66 : Covered 22222201858 22226396162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_67 : Covered 22226396162 22230590466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_68 : Covered 22230590466 22234784770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_69 : Covered 22234784770 22238979074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_70 : Covered 22238979074 22243173378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_71 : Covered 22243173378 22247367682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
