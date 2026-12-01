import GoldbachBand06Common
import GoldbachBand06Shard10_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_8 : Covered 72981668866 72985863170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_9 : Covered 72985863170 72990057474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_10 : Covered 72990057474 72994251778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_11 : Covered 72994251778 72998446082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_12 : Covered 72998446082 73002640386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_13 : Covered 73002640386 73006834690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_14 : Covered 73006834690 73011028994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_15 : Covered 73011028994 73015223298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
