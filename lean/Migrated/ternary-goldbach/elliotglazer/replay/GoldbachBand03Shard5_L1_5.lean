import GoldbachBand03Common
import GoldbachBand03Shard5_L0_5
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr5_40 : Covered 24797504514 24801698818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_41 : Covered 24801698818 24805893122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_42 : Covered 24805893122 24810087426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_43 : Covered 24810087426 24814281730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_44 : Covered 24814281730 24818476034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_45 : Covered 24818476034 24822670338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_46 : Covered 24822670338 24826864642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr5_47 : Covered 24826864642 24831058946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r5_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
