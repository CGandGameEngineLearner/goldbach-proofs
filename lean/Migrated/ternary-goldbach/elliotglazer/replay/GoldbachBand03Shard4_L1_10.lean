import GoldbachBand03Common
import GoldbachBand03Shard4_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_80 : Covered 24428405762 24432600066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_81 : Covered 24432600066 24436794370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_82 : Covered 24436794370 24440988674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_83 : Covered 24440988674 24445182978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_84 : Covered 24445182978 24449377282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_85 : Covered 24449377282 24453571586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_86 : Covered 24453571586 24457765890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_87 : Covered 24457765890 24461960194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
