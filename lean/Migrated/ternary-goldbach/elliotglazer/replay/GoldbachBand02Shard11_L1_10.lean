import GoldbachBand02Common
import GoldbachBand02Shard11_L0_10
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr11_80 : Covered 21744051202 21748245506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_81 : Covered 21748245506 21752439810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_82 : Covered 21752439810 21756634114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_83 : Covered 21756634114 21760828418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_84 : Covered 21760828418 21765022722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_85 : Covered 21765022722 21769217026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_86 : Covered 21769217026 21773411330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr11_87 : Covered 21773411330 21777605634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r11_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
