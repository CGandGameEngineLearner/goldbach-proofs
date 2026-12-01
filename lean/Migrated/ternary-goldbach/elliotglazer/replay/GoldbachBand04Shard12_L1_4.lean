import GoldbachBand04Common
import GoldbachBand04Shard12_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_32 : Covered 38185722882 38189917186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_33 : Covered 38189917186 38194111490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_34 : Covered 38194111490 38198305794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_35 : Covered 38198305794 38202500098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_36 : Covered 38202500098 38206694402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_37 : Covered 38206694402 38210888706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_38 : Covered 38210888706 38215083010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_39 : Covered 38215083010 38219277314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
