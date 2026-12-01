import GoldbachBand03Common
import GoldbachBand03Shard10_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_80 : Covered 27649631234 27653825538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_81 : Covered 27653825538 27658019842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_82 : Covered 27658019842 27662214146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_83 : Covered 27662214146 27666408450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_84 : Covered 27666408450 27670602754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_85 : Covered 27670602754 27674797058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_86 : Covered 27674797058 27678991362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_87 : Covered 27678991362 27683185666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
