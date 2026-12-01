import GoldbachBand06Common
import GoldbachBand06Shard42_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr42_0 : Covered 90127983618 90132177922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_1 : Covered 90132177922 90136372226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_2 : Covered 90136372226 90140566530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_3 : Covered 90140566530 90144760834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_4 : Covered 90144760834 90148955138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_5 : Covered 90148955138 90153149442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_6 : Covered 90153149442 90157343746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_7 : Covered 90157343746 90161538050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
