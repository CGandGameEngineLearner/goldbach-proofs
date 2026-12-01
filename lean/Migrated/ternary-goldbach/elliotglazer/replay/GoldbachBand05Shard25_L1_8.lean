import GoldbachBand05Common
import GoldbachBand05Shard25_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_64 : Covered 59794777090 59798971394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_65 : Covered 59798971394 59803165698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_66 : Covered 59803165698 59807360002 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_67 : Covered 59807360002 59811554306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_68 : Covered 59811554306 59815748610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_69 : Covered 59815748610 59819942914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_70 : Covered 59819942914 59824137218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_71 : Covered 59824137218 59828331522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
