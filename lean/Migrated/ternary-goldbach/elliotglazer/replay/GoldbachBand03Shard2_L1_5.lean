import GoldbachBand03Common
import GoldbachBand03Shard2_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_40 : Covered 23186891778 23191086082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_41 : Covered 23191086082 23195280386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_42 : Covered 23195280386 23199474690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_43 : Covered 23199474690 23203668994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_44 : Covered 23203668994 23207863298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_45 : Covered 23207863298 23212057602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_46 : Covered 23212057602 23216251906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_47 : Covered 23216251906 23220446210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
