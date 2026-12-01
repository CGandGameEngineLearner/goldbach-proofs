import GoldbachBand05Common
import GoldbachBand05Shard11_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_8 : Covered 52043703298 52047897602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_9 : Covered 52047897602 52052091906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_10 : Covered 52052091906 52056286210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_11 : Covered 52056286210 52060480514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_12 : Covered 52060480514 52064674818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_13 : Covered 52064674818 52068869122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_14 : Covered 52068869122 52073063426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_15 : Covered 52073063426 52077257730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
