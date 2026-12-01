import GoldbachBand05Common
import GoldbachBand05Shard2_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_64 : Covered 47446746114 47450940418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_65 : Covered 47450940418 47455134722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_66 : Covered 47455134722 47459329026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_67 : Covered 47459329026 47463523330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_68 : Covered 47463523330 47467717634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_69 : Covered 47467717634 47471911938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_70 : Covered 47471911938 47476106242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_71 : Covered 47476106242 47480300546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
