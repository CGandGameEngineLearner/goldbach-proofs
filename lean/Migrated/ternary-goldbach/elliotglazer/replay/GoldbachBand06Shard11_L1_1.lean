import GoldbachBand06Common
import GoldbachBand06Shard11_L0_1
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_8 : Covered 73518539778 73522734082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_9 : Covered 73522734082 73526928386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_10 : Covered 73526928386 73531122690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_11 : Covered 73531122690 73535316994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_12 : Covered 73535316994 73539511298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_13 : Covered 73539511298 73543705602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_14 : Covered 73543705602 73547899906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_15 : Covered 73547899906 73552094210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
