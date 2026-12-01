import GoldbachBand05Common
import GoldbachBand05Shard3_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_24 : Covered 47815844866 47820039170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_25 : Covered 47820039170 47824233474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_26 : Covered 47824233474 47828427778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_27 : Covered 47828427778 47832622082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_28 : Covered 47832622082 47836816386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_29 : Covered 47836816386 47841010690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_30 : Covered 47841010690 47845204994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_31 : Covered 47845204994 47849399298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
