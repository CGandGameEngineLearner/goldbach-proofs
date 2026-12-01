import GoldbachBand06Common
import GoldbachBand06Shard32_L0_14
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_112 : Covered 85229036546 85233230850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_112 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_113 : Covered 85233230850 85237425154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_113 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_114 : Covered 85237425154 85241619458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_114 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_115 : Covered 85241619458 85245813762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_115 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_116 : Covered 85245813762 85250008066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_116 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_117 : Covered 85250008066 85254202370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_117 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_118 : Covered 85254202370 85258396674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_118 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_119 : Covered 85258396674 85262590978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_119 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
