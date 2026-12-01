import GoldbachBand01Common
import GoldbachBand01Shard5_L0_15
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_120 : Covered 14395630594 14399824898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_121 : Covered 14399824898 14404019202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_122 : Covered 14404019202 14408213506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_123 : Covered 14408213506 14412407810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_124 : Covered 14412407810 14416602114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_125 : Covered 14416602114 14420796418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_126 : Covered 14420796418 14424990722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_127 : Covered 14424990722 14429185026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
