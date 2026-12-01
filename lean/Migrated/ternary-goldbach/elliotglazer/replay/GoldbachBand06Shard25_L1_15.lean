import GoldbachBand06Common
import GoldbachBand06Shard25_L0_15
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_120 : Covered 81504494594 81508688898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_121 : Covered 81508688898 81512883202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_122 : Covered 81512883202 81517077506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_123 : Covered 81517077506 81521271810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_124 : Covered 81521271810 81525466114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_125 : Covered 81525466114 81529660418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_126 : Covered 81529660418 81533854722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_127 : Covered 81533854722 81538049026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
