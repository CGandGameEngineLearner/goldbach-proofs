import GoldbachBand05Common
import GoldbachBand05Shard4_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_80 : Covered 48587596802 48591791106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_81 : Covered 48591791106 48595985410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_82 : Covered 48595985410 48600179714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_83 : Covered 48600179714 48604374018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_84 : Covered 48604374018 48608568322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_85 : Covered 48608568322 48612762626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_86 : Covered 48612762626 48616956930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_87 : Covered 48616956930 48621151234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
