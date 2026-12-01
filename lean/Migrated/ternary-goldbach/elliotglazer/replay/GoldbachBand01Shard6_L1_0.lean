import GoldbachBand01Common
import GoldbachBand01Shard6_L0_0
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_0 : Covered 14429185026 14433379330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_1 : Covered 14433379330 14437573634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_2 : Covered 14437573634 14441767938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_3 : Covered 14441767938 14445962242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_4 : Covered 14445962242 14450156546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_5 : Covered 14450156546 14454350850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_6 : Covered 14454350850 14458545154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_7 : Covered 14458545154 14462739458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
