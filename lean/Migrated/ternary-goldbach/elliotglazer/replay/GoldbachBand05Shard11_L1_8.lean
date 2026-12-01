import GoldbachBand05Common
import GoldbachBand05Shard11_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_64 : Covered 52278584322 52282778626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_65 : Covered 52282778626 52286972930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_66 : Covered 52286972930 52291167234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_67 : Covered 52291167234 52295361538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_68 : Covered 52295361538 52299555842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_69 : Covered 52299555842 52303750146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_70 : Covered 52303750146 52307944450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_71 : Covered 52307944450 52312138754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
