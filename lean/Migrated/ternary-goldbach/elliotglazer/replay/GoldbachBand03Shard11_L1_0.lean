import GoldbachBand03Common
import GoldbachBand03Shard11_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_0 : Covered 27850957826 27855152130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_1 : Covered 27855152130 27859346434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_2 : Covered 27859346434 27863540738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_3 : Covered 27863540738 27867735042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_4 : Covered 27867735042 27871929346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_5 : Covered 27871929346 27876123650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_6 : Covered 27876123650 27880317954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_7 : Covered 27880317954 27884512258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
