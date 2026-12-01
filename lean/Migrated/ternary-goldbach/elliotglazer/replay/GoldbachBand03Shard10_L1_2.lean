import GoldbachBand03Common
import GoldbachBand03Shard10_L0_2
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_16 : Covered 27381195778 27385390082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_17 : Covered 27385390082 27389584386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_18 : Covered 27389584386 27393778690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_19 : Covered 27393778690 27397972994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_20 : Covered 27397972994 27402167298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_21 : Covered 27402167298 27406361602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_22 : Covered 27406361602 27410555906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_23 : Covered 27410555906 27414750210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
