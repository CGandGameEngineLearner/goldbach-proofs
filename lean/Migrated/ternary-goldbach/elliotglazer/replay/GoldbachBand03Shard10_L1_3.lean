import GoldbachBand03Common
import GoldbachBand03Shard10_L0_3
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_24 : Covered 27414750210 27418944514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_25 : Covered 27418944514 27423138818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_26 : Covered 27423138818 27427333122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_27 : Covered 27427333122 27431527426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_28 : Covered 27431527426 27435721730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_29 : Covered 27435721730 27439916034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_30 : Covered 27439916034 27444110338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_31 : Covered 27444110338 27448304642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
