import GoldbachBand05Common
import GoldbachBand05Shard16_L0_6
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr16_48 : Covered 54895830018 54900024322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_48 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_49 : Covered 54900024322 54904218626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_49 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_50 : Covered 54904218626 54908412930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_50 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_51 : Covered 54908412930 54912607234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_51 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_52 : Covered 54912607234 54916801538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_52 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_53 : Covered 54916801538 54920995842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_53 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_54 : Covered 54920995842 54925190146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_54 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr16_55 : Covered 54925190146 54929384450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r16_55 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
