import GoldbachBand04Common
import GoldbachBand04Shard19_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr19_16 : Covered 41876710402 41880904706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_17 : Covered 41880904706 41885099010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_18 : Covered 41885099010 41889293314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_19 : Covered 41889293314 41893487618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_20 : Covered 41893487618 41897681922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_21 : Covered 41897681922 41901876226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_22 : Covered 41901876226 41906070530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_23 : Covered 41906070530 41910264834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
