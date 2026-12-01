import GoldbachBand05Common
import GoldbachBand05Shard15_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_80 : Covered 54493176834 54497371138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_81 : Covered 54497371138 54501565442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_82 : Covered 54501565442 54505759746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_83 : Covered 54505759746 54509954050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_84 : Covered 54509954050 54514148354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_85 : Covered 54514148354 54518342658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_86 : Covered 54518342658 54522536962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_87 : Covered 54522536962 54526731266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
