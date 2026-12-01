import GoldbachBand05Common
import GoldbachBand05Shard13_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_0 : Covered 53083890690 53088084994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_1 : Covered 53088084994 53092279298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_2 : Covered 53092279298 53096473602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_3 : Covered 53096473602 53100667906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_4 : Covered 53100667906 53104862210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_5 : Covered 53104862210 53109056514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_6 : Covered 53109056514 53113250818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_7 : Covered 53113250818 53117445122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
