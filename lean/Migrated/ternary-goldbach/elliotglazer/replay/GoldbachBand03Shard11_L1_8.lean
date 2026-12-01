import GoldbachBand03Common
import GoldbachBand03Shard11_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_64 : Covered 28119393282 28123587586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_65 : Covered 28123587586 28127781890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_66 : Covered 28127781890 28131976194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_67 : Covered 28131976194 28136170498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_68 : Covered 28136170498 28140364802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_69 : Covered 28140364802 28144559106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_70 : Covered 28144559106 28148753410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_71 : Covered 28148753410 28152947714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
