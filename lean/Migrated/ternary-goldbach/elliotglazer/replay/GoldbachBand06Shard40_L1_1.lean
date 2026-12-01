import GoldbachBand06Common
import GoldbachBand06Shard40_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr40_8 : Covered 89087796226 89091990530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_9 : Covered 89091990530 89096184834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_10 : Covered 89096184834 89100379138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_11 : Covered 89100379138 89104573442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_12 : Covered 89104573442 89108767746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_13 : Covered 89108767746 89112962050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_14 : Covered 89112962050 89117156354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_15 : Covered 89117156354 89121350658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
