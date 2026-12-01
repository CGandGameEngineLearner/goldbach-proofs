import GoldbachBand06Common
import GoldbachBand06Shard13_L0_13
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_104 : Covered 74994934786 74999129090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_104 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_105 : Covered 74999129090 75003323394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_105 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_106 : Covered 75003323394 75007517698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_106 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_107 : Covered 75007517698 75011712002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_107 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_108 : Covered 75011712002 75015906306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_108 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_109 : Covered 75015906306 75020100610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_109 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_110 : Covered 75020100610 75024294914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_110 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_111 : Covered 75024294914 75028489218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_111 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
