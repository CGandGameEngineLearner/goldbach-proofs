import GoldbachBand02Common
import GoldbachBand02Shard2_L0_1
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_8 : Covered 16610223106 16614417410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_9 : Covered 16614417410 16618611714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_10 : Covered 16618611714 16622806018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_11 : Covered 16622806018 16627000322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_12 : Covered 16627000322 16631194626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_13 : Covered 16631194626 16635388930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_14 : Covered 16635388930 16639583234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_15 : Covered 16639583234 16643777538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
