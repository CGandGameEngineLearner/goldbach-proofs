import GoldbachBand06Common
import GoldbachBand06Shard11_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_32 : Covered 73619203074 73623397378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_33 : Covered 73623397378 73627591682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_34 : Covered 73627591682 73631785986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_35 : Covered 73631785986 73635980290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_36 : Covered 73635980290 73640174594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_37 : Covered 73640174594 73644368898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_38 : Covered 73644368898 73648563202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_39 : Covered 73648563202 73652757506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
