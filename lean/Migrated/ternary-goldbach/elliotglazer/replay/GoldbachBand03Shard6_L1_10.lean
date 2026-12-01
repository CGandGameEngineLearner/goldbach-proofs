import GoldbachBand03Common
import GoldbachBand03Shard6_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_80 : Covered 25502147586 25506341890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_81 : Covered 25506341890 25510536194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_82 : Covered 25510536194 25514730498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_83 : Covered 25514730498 25518924802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_84 : Covered 25518924802 25523119106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_85 : Covered 25523119106 25527313410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_86 : Covered 25527313410 25531507714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_87 : Covered 25531507714 25535702018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
