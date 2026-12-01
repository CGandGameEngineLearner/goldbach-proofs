import GoldbachBand03Common
import GoldbachBand03Shard15_L0_15
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_120 : Covered 30501757954 30505952258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_121 : Covered 30505952258 30510146562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_122 : Covered 30510146562 30514340866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_123 : Covered 30514340866 30518535170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_124 : Covered 30518535170 30522729474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_125 : Covered 30522729474 30526923778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_126 : Covered 30526923778 30531118082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_127 : Covered 30531118082 30535312386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
