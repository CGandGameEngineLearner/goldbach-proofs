import GoldbachBand02Common
import GoldbachBand02Shard11_L0_3
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_24 : Covered 21509170178 21513364482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_24 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_25 : Covered 21513364482 21517558786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_26 : Covered 21517558786 21521753090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_27 : Covered 21521753090 21525947394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_27 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_28 : Covered 21525947394 21530141698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_28 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_29 : Covered 21530141698 21534336002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_29 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_30 : Covered 21534336002 21538530306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_31 : Covered 21538530306 21542724610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_31 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
