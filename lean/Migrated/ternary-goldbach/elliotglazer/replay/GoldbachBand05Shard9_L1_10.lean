import GoldbachBand05Common
import GoldbachBand05Shard9_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_80 : Covered 51271951362 51276145666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_81 : Covered 51276145666 51280339970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_82 : Covered 51280339970 51284534274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_83 : Covered 51284534274 51288728578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_84 : Covered 51288728578 51292922882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_85 : Covered 51292922882 51297117186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_86 : Covered 51297117186 51301311490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_87 : Covered 51301311490 51305505794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
