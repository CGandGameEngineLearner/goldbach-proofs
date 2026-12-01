import GoldbachBand05Common
import GoldbachBand05Shard5_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_24 : Covered 48889586690 48893780994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_25 : Covered 48893780994 48897975298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_26 : Covered 48897975298 48902169602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_27 : Covered 48902169602 48906363906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_28 : Covered 48906363906 48910558210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_29 : Covered 48910558210 48914752514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_30 : Covered 48914752514 48918946818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_31 : Covered 48918946818 48923141122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
