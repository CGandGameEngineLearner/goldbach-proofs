import GoldbachBand03Common
import GoldbachBand03Shard5_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_80 : Covered 24965276674 24969470978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_81 : Covered 24969470978 24973665282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_82 : Covered 24973665282 24977859586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_83 : Covered 24977859586 24982053890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_84 : Covered 24982053890 24986248194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_85 : Covered 24986248194 24990442498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_86 : Covered 24990442498 24994636802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_87 : Covered 24994636802 24998831106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
