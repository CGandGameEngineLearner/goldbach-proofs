import GoldbachBand02Common
import GoldbachBand02Shard11_L0_5
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_40 : Covered 21576279042 21580473346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_41 : Covered 21580473346 21584667650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_42 : Covered 21584667650 21588861954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_43 : Covered 21588861954 21593056258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_44 : Covered 21593056258 21597250562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_45 : Covered 21597250562 21601444866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_46 : Covered 21601444866 21605639170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_47 : Covered 21605639170 21609833474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
