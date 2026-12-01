import GoldbachBand02Common
import GoldbachBand02Shard10_L0_10
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_80 : Covered 21207180290 21211374594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_81 : Covered 21211374594 21215568898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_82 : Covered 21215568898 21219763202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_83 : Covered 21219763202 21223957506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_84 : Covered 21223957506 21228151810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_85 : Covered 21228151810 21232346114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_86 : Covered 21232346114 21236540418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_87 : Covered 21236540418 21240734722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
