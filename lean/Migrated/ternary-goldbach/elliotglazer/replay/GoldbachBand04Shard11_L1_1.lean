import GoldbachBand04Common
import GoldbachBand04Shard11_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_8 : Covered 37548188674 37552382978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_9 : Covered 37552382978 37556577282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_10 : Covered 37556577282 37560771586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_11 : Covered 37560771586 37564965890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_12 : Covered 37564965890 37569160194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_13 : Covered 37569160194 37573354498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_14 : Covered 37573354498 37577548802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_15 : Covered 37577548802 37581743106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
