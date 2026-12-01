import GoldbachBand05Common
import GoldbachBand05Shard11_L0_10
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_80 : Covered 52345693186 52349887490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_81 : Covered 52349887490 52354081794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_82 : Covered 52354081794 52358276098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_83 : Covered 52358276098 52362470402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_84 : Covered 52362470402 52366664706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_85 : Covered 52366664706 52370859010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_86 : Covered 52370859010 52375053314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_87 : Covered 52375053314 52379247618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
