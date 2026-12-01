import GoldbachBand01Common
import GoldbachBand01Shard5_L0_1
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_8 : Covered 13925868546 13930062850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_9 : Covered 13930062850 13934257154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_10 : Covered 13934257154 13938451458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_11 : Covered 13938451458 13942645762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_12 : Covered 13942645762 13946840066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_13 : Covered 13946840066 13951034370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_14 : Covered 13951034370 13955228674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_15 : Covered 13955228674 13959422978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
