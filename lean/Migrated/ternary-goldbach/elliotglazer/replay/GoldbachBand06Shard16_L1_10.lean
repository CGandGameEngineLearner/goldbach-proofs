import GoldbachBand06Common
import GoldbachBand06Shard16_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_80 : Covered 76504884226 76509078530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_81 : Covered 76509078530 76513272834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_82 : Covered 76513272834 76517467138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_83 : Covered 76517467138 76521661442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_84 : Covered 76521661442 76525855746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_85 : Covered 76525855746 76530050050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_86 : Covered 76530050050 76534244354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_87 : Covered 76534244354 76538438658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
