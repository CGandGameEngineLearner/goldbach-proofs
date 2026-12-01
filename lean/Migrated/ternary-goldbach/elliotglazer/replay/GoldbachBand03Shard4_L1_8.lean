import GoldbachBand03Common
import GoldbachBand03Shard4_L0_8
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_64 : Covered 24361296898 24365491202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_65 : Covered 24365491202 24369685506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_66 : Covered 24369685506 24373879810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_67 : Covered 24373879810 24378074114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_68 : Covered 24378074114 24382268418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_69 : Covered 24382268418 24386462722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_70 : Covered 24386462722 24390657026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_71 : Covered 24390657026 24394851330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
