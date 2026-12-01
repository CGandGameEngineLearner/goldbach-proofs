import GoldbachBand01Common
import GoldbachBand01Shard6_L0_1
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_8 : Covered 14462739458 14466933762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_9 : Covered 14466933762 14471128066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_10 : Covered 14471128066 14475322370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_11 : Covered 14475322370 14479516674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_12 : Covered 14479516674 14483710978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_13 : Covered 14483710978 14487905282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_14 : Covered 14487905282 14492099586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_15 : Covered 14492099586 14496293890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
