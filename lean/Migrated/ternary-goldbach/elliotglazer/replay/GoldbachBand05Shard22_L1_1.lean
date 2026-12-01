import GoldbachBand05Common
import GoldbachBand05Shard22_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_8 : Covered 57949283330 57953477634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_9 : Covered 57953477634 57957671938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_10 : Covered 57957671938 57961866242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_11 : Covered 57961866242 57966060546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_12 : Covered 57966060546 57970254850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_13 : Covered 57970254850 57974449154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_14 : Covered 57974449154 57978643458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_15 : Covered 57978643458 57982837762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
