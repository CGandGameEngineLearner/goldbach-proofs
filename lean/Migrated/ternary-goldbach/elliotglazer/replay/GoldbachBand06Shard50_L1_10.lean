import GoldbachBand06Common
import GoldbachBand06Shard50_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr50_80 : Covered 94758495234 94762689538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_81 : Covered 94762689538 94766883842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_82 : Covered 94766883842 94771078146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_83 : Covered 94771078146 94775272450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_84 : Covered 94775272450 94779466754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_85 : Covered 94779466754 94783661058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_86 : Covered 94783661058 94787855362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_87 : Covered 94787855362 94792049666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
