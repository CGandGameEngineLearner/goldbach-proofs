import GoldbachBand04Common
import GoldbachBand04Shard10_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_16 : Covered 37044872194 37049066498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_17 : Covered 37049066498 37053260802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_18 : Covered 37053260802 37057455106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_19 : Covered 37057455106 37061649410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_20 : Covered 37061649410 37065843714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_21 : Covered 37065843714 37070038018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_22 : Covered 37070038018 37074232322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_23 : Covered 37074232322 37078426626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
