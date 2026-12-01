import GoldbachBand03Common
import GoldbachBand03Shard2_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_0 : Covered 23019119618 23023313922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_1 : Covered 23023313922 23027508226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_2 : Covered 23027508226 23031702530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_3 : Covered 23031702530 23035896834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_4 : Covered 23035896834 23040091138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_5 : Covered 23040091138 23044285442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_6 : Covered 23044285442 23048479746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_7 : Covered 23048479746 23052674050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
