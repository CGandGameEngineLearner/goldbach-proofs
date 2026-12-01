import GoldbachBand03Common
import GoldbachBand03Shard7_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr7_32 : Covered 25837691906 25841886210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_33 : Covered 25841886210 25846080514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_34 : Covered 25846080514 25850274818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_35 : Covered 25850274818 25854469122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_36 : Covered 25854469122 25858663426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_37 : Covered 25858663426 25862857730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_38 : Covered 25862857730 25867052034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr7_39 : Covered 25867052034 25871246338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r7_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
