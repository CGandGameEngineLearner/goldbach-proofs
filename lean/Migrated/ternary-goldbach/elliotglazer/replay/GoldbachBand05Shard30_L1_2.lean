import GoldbachBand05Common
import GoldbachBand05Shard30_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_16 : Covered 62277805058 62281999362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_17 : Covered 62281999362 62286193666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_18 : Covered 62286193666 62290387970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_19 : Covered 62290387970 62294582274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_20 : Covered 62294582274 62298776578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_21 : Covered 62298776578 62302970882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_22 : Covered 62302970882 62307165186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_23 : Covered 62307165186 62311359490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
