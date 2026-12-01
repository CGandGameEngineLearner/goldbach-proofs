import GoldbachBand01Common
import GoldbachBand01Shard1_L0_12
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_96 : Covered 12147483650 12151677954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_97 : Covered 12151677954 12155872258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_97 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_98 : Covered 12155872258 12160066562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_99 : Covered 12160066562 12164260866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_100 : Covered 12164260866 12168455170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_100 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_101 : Covered 12168455170 12172649474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_102 : Covered 12172649474 12176843778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_102 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_103 : Covered 12176843778 12181038082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_103 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
