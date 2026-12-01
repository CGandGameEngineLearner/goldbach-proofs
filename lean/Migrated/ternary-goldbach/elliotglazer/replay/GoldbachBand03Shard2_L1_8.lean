import GoldbachBand03Common
import GoldbachBand03Shard2_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_64 : Covered 23287555074 23291749378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_65 : Covered 23291749378 23295943682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_66 : Covered 23295943682 23300137986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_67 : Covered 23300137986 23304332290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_68 : Covered 23304332290 23308526594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_69 : Covered 23308526594 23312720898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_70 : Covered 23312720898 23316915202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_71 : Covered 23316915202 23321109506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
