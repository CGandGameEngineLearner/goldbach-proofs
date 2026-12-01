import GoldbachBand03Common
import GoldbachBand03Shard12_L0_15
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_120 : Covered 28891145218 28895339522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_121 : Covered 28895339522 28899533826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_122 : Covered 28899533826 28903728130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_123 : Covered 28903728130 28907922434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_124 : Covered 28907922434 28912116738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_125 : Covered 28912116738 28916311042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_126 : Covered 28916311042 28920505346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_127 : Covered 28920505346 28924699650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
