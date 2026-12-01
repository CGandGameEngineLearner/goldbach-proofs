import GoldbachBand05Common
import GoldbachBand05Shard4_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_64 : Covered 48520487938 48524682242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_65 : Covered 48524682242 48528876546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_66 : Covered 48528876546 48533070850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_67 : Covered 48533070850 48537265154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_68 : Covered 48537265154 48541459458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_69 : Covered 48541459458 48545653762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_70 : Covered 48545653762 48549848066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_71 : Covered 48549848066 48554042370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
