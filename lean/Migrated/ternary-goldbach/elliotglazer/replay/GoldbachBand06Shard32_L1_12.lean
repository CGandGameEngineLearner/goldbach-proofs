import GoldbachBand06Common
import GoldbachBand06Shard32_L0_12
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_96 : Covered 85161927682 85166121986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_97 : Covered 85166121986 85170316290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_97 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_98 : Covered 85170316290 85174510594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_99 : Covered 85174510594 85178704898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_100 : Covered 85178704898 85182899202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_101 : Covered 85182899202 85187093506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_102 : Covered 85187093506 85191287810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_103 : Covered 85191287810 85195482114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_103 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
