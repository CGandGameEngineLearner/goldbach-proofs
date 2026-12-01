import GoldbachBand06Common
import GoldbachBand06Shard52_L0_15
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr52_120 : Covered 96000009218 96004203522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_121 : Covered 96004203522 96008397826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_122 : Covered 96008397826 96012592130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_123 : Covered 96012592130 96016786434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_124 : Covered 96016786434 96020980738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_125 : Covered 96020980738 96025175042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_126 : Covered 96025175042 96029369346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr52_127 : Covered 96029369346 96033563650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r52_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
