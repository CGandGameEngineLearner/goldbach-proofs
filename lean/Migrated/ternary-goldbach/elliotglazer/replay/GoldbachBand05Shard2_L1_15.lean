import GoldbachBand05Common
import GoldbachBand05Shard2_L0_15
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_120 : Covered 47681627138 47685821442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_121 : Covered 47685821442 47690015746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_122 : Covered 47690015746 47694210050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_123 : Covered 47694210050 47698404354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_124 : Covered 47698404354 47702598658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_125 : Covered 47702598658 47706792962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_126 : Covered 47706792962 47710987266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_127 : Covered 47710987266 47715181570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
