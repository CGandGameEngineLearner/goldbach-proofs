import GoldbachBand06Common
import GoldbachBand06Shard4_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_80 : Covered 70062433282 70066627586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_81 : Covered 70066627586 70070821890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_82 : Covered 70070821890 70075016194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_83 : Covered 70075016194 70079210498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_84 : Covered 70079210498 70083404802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_85 : Covered 70083404802 70087599106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_86 : Covered 70087599106 70091793410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_87 : Covered 70091793410 70095987714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
