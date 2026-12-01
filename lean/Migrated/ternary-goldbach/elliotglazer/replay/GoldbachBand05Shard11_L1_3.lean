import GoldbachBand05Common
import GoldbachBand05Shard11_L0_3
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_24 : Covered 52110812162 52115006466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_25 : Covered 52115006466 52119200770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_26 : Covered 52119200770 52123395074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_27 : Covered 52123395074 52127589378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_28 : Covered 52127589378 52131783682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_29 : Covered 52131783682 52135977986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_30 : Covered 52135977986 52140172290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_31 : Covered 52140172290 52144366594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
