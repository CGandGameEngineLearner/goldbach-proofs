import GoldbachBand06Common
import GoldbachBand06Shard17_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_0 : Covered 76706210818 76710405122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_1 : Covered 76710405122 76714599426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_2 : Covered 76714599426 76718793730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_3 : Covered 76718793730 76722988034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_4 : Covered 76722988034 76727182338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_5 : Covered 76727182338 76731376642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_6 : Covered 76731376642 76735570946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_7 : Covered 76735570946 76739765250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
