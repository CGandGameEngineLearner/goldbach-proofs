import GoldbachBand05Common
import GoldbachBand05Shard5_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_64 : Covered 49057358850 49061553154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_65 : Covered 49061553154 49065747458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_66 : Covered 49065747458 49069941762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_67 : Covered 49069941762 49074136066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_68 : Covered 49074136066 49078330370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_69 : Covered 49078330370 49082524674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_70 : Covered 49082524674 49086718978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_71 : Covered 49086718978 49090913282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
