import GoldbachBand03Common
import GoldbachBand03Shard1_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_32 : Covered 22616466434 22620660738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_33 : Covered 22620660738 22624855042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_34 : Covered 22624855042 22629049346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_35 : Covered 22629049346 22633243650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_36 : Covered 22633243650 22637437954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_37 : Covered 22637437954 22641632258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_38 : Covered 22641632258 22645826562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_39 : Covered 22645826562 22650020866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
