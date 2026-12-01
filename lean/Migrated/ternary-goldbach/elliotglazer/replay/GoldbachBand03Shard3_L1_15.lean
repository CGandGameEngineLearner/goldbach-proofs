import GoldbachBand03Common
import GoldbachBand03Shard3_L0_15
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_120 : Covered 24059307010 24063501314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_121 : Covered 24063501314 24067695618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_122 : Covered 24067695618 24071889922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_123 : Covered 24071889922 24076084226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_124 : Covered 24076084226 24080278530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_125 : Covered 24080278530 24084472834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_126 : Covered 24084472834 24088667138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_127 : Covered 24088667138 24092861442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
