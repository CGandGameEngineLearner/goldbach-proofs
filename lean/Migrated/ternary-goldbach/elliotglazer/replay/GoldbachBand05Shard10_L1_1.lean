import GoldbachBand05Common
import GoldbachBand05Shard10_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_8 : Covered 51506832386 51511026690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_9 : Covered 51511026690 51515220994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_10 : Covered 51515220994 51519415298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_11 : Covered 51519415298 51523609602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_12 : Covered 51523609602 51527803906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_13 : Covered 51527803906 51531998210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_14 : Covered 51531998210 51536192514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_15 : Covered 51536192514 51540386818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
