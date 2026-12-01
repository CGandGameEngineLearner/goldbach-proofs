import GoldbachBand04Common
import GoldbachBand04Shard5_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_80 : Covered 34628953090 34633147394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_81 : Covered 34633147394 34637341698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_82 : Covered 34637341698 34641536002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_83 : Covered 34641536002 34645730306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_84 : Covered 34645730306 34649924610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_85 : Covered 34649924610 34654118914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_86 : Covered 34654118914 34658313218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_87 : Covered 34658313218 34662507522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
