import GoldbachBand01Common
import GoldbachBand01Shard4_L0_0
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_0 : Covered 13355443202 13359637506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_1 : Covered 13359637506 13363831810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_2 : Covered 13363831810 13368026114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_3 : Covered 13368026114 13372220418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_4 : Covered 13372220418 13376414722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_5 : Covered 13376414722 13380609026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_6 : Covered 13380609026 13384803330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_7 : Covered 13384803330 13388997634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
