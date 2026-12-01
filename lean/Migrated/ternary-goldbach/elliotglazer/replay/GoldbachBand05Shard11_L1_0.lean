import GoldbachBand05Common
import GoldbachBand05Shard11_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_0 : Covered 52010148866 52014343170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_1 : Covered 52014343170 52018537474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_2 : Covered 52018537474 52022731778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_3 : Covered 52022731778 52026926082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_4 : Covered 52026926082 52031120386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_5 : Covered 52031120386 52035314690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_6 : Covered 52035314690 52039508994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_7 : Covered 52039508994 52043703298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
