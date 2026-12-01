import GoldbachBand04Common
import GoldbachBand04Shard12_L0_10
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_80 : Covered 38387049474 38391243778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_81 : Covered 38391243778 38395438082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_82 : Covered 38395438082 38399632386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_83 : Covered 38399632386 38403826690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_84 : Covered 38403826690 38408020994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_85 : Covered 38408020994 38412215298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_86 : Covered 38412215298 38416409602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_87 : Covered 38416409602 38420603906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
