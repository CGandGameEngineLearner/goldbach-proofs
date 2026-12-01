import GoldbachBand05Common
import GoldbachBand05Shard19_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr19_80 : Covered 56640660482 56644854786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_81 : Covered 56644854786 56649049090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_82 : Covered 56649049090 56653243394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_83 : Covered 56653243394 56657437698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_84 : Covered 56657437698 56661632002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_85 : Covered 56661632002 56665826306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_86 : Covered 56665826306 56670020610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_87 : Covered 56670020610 56674214914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
