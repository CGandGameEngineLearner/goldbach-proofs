import GoldbachBand06Common
import GoldbachBand06Shard25_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_32 : Covered 81135395842 81139590146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_33 : Covered 81139590146 81143784450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_34 : Covered 81143784450 81147978754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_35 : Covered 81147978754 81152173058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_36 : Covered 81152173058 81156367362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_37 : Covered 81156367362 81160561666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_38 : Covered 81160561666 81164755970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_39 : Covered 81164755970 81168950274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
