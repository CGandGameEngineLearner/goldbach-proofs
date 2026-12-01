import GoldbachBand06Common
import GoldbachBand06Shard4_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_32 : Covered 69861106690 69865300994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_33 : Covered 69865300994 69869495298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_34 : Covered 69869495298 69873689602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_35 : Covered 69873689602 69877883906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_36 : Covered 69877883906 69882078210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_37 : Covered 69882078210 69886272514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_38 : Covered 69886272514 69890466818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_39 : Covered 69890466818 69894661122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
