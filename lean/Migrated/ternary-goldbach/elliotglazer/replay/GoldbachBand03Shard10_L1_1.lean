import GoldbachBand03Common
import GoldbachBand03Shard10_L0_1
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_8 : Covered 27347641346 27351835650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_9 : Covered 27351835650 27356029954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_10 : Covered 27356029954 27360224258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_11 : Covered 27360224258 27364418562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_12 : Covered 27364418562 27368612866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_13 : Covered 27368612866 27372807170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_14 : Covered 27372807170 27377001474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_15 : Covered 27377001474 27381195778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
