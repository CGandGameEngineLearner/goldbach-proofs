import GoldbachBand05Common
import GoldbachBand05Shard25_L0_0
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_0 : Covered 59526341634 59530535938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_1 : Covered 59530535938 59534730242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_2 : Covered 59534730242 59538924546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_3 : Covered 59538924546 59543118850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_4 : Covered 59543118850 59547313154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_5 : Covered 59547313154 59551507458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_6 : Covered 59551507458 59555701762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_7 : Covered 59555701762 59559896066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
