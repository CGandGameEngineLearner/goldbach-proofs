import GoldbachBand03Common
import GoldbachBand03Shard5_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_24 : Covered 24730395650 24734589954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_25 : Covered 24734589954 24738784258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_26 : Covered 24738784258 24742978562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_27 : Covered 24742978562 24747172866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_28 : Covered 24747172866 24751367170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_29 : Covered 24751367170 24755561474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_30 : Covered 24755561474 24759755778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_31 : Covered 24759755778 24763950082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
