import GoldbachBand01Common
import GoldbachBand01Shard4_L0_5
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_40 : Covered 13523215362 13527409666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_41 : Covered 13527409666 13531603970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_42 : Covered 13531603970 13535798274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_43 : Covered 13535798274 13539992578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_44 : Covered 13539992578 13544186882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_45 : Covered 13544186882 13548381186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_46 : Covered 13548381186 13552575490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_47 : Covered 13552575490 13556769794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
