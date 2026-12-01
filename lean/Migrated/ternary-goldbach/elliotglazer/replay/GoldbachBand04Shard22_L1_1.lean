import GoldbachBand04Common
import GoldbachBand04Shard22_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_8 : Covered 43453768706 43457963010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_9 : Covered 43457963010 43462157314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_10 : Covered 43462157314 43466351618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_11 : Covered 43466351618 43470545922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_12 : Covered 43470545922 43474740226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_13 : Covered 43474740226 43478934530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_14 : Covered 43478934530 43483128834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_15 : Covered 43483128834 43487323138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
