import GoldbachBand04Common
import GoldbachBand04Shard11_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_16 : Covered 37581743106 37585937410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_17 : Covered 37585937410 37590131714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_18 : Covered 37590131714 37594326018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_19 : Covered 37594326018 37598520322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_20 : Covered 37598520322 37602714626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_21 : Covered 37602714626 37606908930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_22 : Covered 37606908930 37611103234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_23 : Covered 37611103234 37615297538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
