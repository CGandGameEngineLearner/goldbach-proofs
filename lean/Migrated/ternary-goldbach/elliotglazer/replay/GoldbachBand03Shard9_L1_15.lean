import GoldbachBand03Common
import GoldbachBand03Shard9_L0_15
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_120 : Covered 27280532482 27284726786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_121 : Covered 27284726786 27288921090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_122 : Covered 27288921090 27293115394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_123 : Covered 27293115394 27297309698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_124 : Covered 27297309698 27301504002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_125 : Covered 27301504002 27305698306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_126 : Covered 27305698306 27309892610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_127 : Covered 27309892610 27314086914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
