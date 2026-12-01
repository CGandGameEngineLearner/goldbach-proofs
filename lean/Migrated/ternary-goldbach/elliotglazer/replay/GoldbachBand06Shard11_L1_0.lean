import GoldbachBand06Common
import GoldbachBand06Shard11_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_0 : Covered 73484985346 73489179650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_1 : Covered 73489179650 73493373954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_2 : Covered 73493373954 73497568258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_3 : Covered 73497568258 73501762562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_4 : Covered 73501762562 73505956866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_5 : Covered 73505956866 73510151170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_6 : Covered 73510151170 73514345474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_7 : Covered 73514345474 73518539778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
