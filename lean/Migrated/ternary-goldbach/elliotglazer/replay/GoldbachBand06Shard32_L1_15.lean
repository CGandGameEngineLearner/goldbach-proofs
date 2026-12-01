import GoldbachBand06Common
import GoldbachBand06Shard32_L0_15
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_120 : Covered 85262590978 85266785282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_121 : Covered 85266785282 85270979586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_122 : Covered 85270979586 85275173890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_123 : Covered 85275173890 85279368194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_124 : Covered 85279368194 85283562498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_125 : Covered 85283562498 85287756802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_126 : Covered 85287756802 85291951106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_127 : Covered 85291951106 85296145410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
