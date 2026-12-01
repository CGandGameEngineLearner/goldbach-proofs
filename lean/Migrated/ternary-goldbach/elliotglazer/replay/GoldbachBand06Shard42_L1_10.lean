import GoldbachBand06Common
import GoldbachBand06Shard42_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr42_80 : Covered 90463527938 90467722242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_81 : Covered 90467722242 90471916546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_82 : Covered 90471916546 90476110850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_83 : Covered 90476110850 90480305154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_84 : Covered 90480305154 90484499458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_85 : Covered 90484499458 90488693762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_86 : Covered 90488693762 90492888066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_87 : Covered 90492888066 90497082370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
