import GoldbachBand05Common
import GoldbachBand05Shard7_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_64 : Covered 50131100674 50135294978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_65 : Covered 50135294978 50139489282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_66 : Covered 50139489282 50143683586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_67 : Covered 50143683586 50147877890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_68 : Covered 50147877890 50152072194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_69 : Covered 50152072194 50156266498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_70 : Covered 50156266498 50160460802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_71 : Covered 50160460802 50164655106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
