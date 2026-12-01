import GoldbachBand05Common
import GoldbachBand05Shard12_L0_15
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_120 : Covered 53050336258 53054530562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_121 : Covered 53054530562 53058724866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_122 : Covered 53058724866 53062919170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_123 : Covered 53062919170 53067113474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_124 : Covered 53067113474 53071307778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_125 : Covered 53071307778 53075502082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_126 : Covered 53075502082 53079696386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_127 : Covered 53079696386 53083890690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
