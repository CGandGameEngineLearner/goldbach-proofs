import GoldbachBand05Common
import GoldbachBand05Shard9_L0_5
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_40 : Covered 51104179202 51108373506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_41 : Covered 51108373506 51112567810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_42 : Covered 51112567810 51116762114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_43 : Covered 51116762114 51120956418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_44 : Covered 51120956418 51125150722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_45 : Covered 51125150722 51129345026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_46 : Covered 51129345026 51133539330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_47 : Covered 51133539330 51137733634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
