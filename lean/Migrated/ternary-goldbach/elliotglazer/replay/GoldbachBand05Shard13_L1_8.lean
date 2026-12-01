import GoldbachBand05Common
import GoldbachBand05Shard13_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr13_64 : Covered 53352326146 53356520450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_65 : Covered 53356520450 53360714754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_66 : Covered 53360714754 53364909058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_67 : Covered 53364909058 53369103362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_68 : Covered 53369103362 53373297666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_69 : Covered 53373297666 53377491970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_70 : Covered 53377491970 53381686274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr13_71 : Covered 53381686274 53385880578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r13_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
