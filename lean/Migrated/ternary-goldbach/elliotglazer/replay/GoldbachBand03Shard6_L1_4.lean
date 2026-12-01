import GoldbachBand03Common
import GoldbachBand03Shard6_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr6_32 : Covered 25300820994 25305015298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_33 : Covered 25305015298 25309209602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_34 : Covered 25309209602 25313403906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_35 : Covered 25313403906 25317598210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_36 : Covered 25317598210 25321792514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_37 : Covered 25321792514 25325986818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_38 : Covered 25325986818 25330181122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr6_39 : Covered 25330181122 25334375426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r6_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
