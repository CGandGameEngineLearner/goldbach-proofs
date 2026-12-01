import GoldbachBand05Common
import GoldbachBand05Shard30_L0_15
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr30_120 : Covered 62714012674 62718206978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_120 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_121 : Covered 62718206978 62722401282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_121 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_122 : Covered 62722401282 62726595586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_122 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_123 : Covered 62726595586 62730789890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_123 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_124 : Covered 62730789890 62734984194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_125 : Covered 62734984194 62739178498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_125 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_126 : Covered 62739178498 62743372802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr30_127 : Covered 62743372802 62747567106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r30_127 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
