import GoldbachBand06Common
import GoldbachBand06Shard9_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_40 : Covered 72579015682 72583209986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_41 : Covered 72583209986 72587404290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_42 : Covered 72587404290 72591598594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_43 : Covered 72591598594 72595792898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_44 : Covered 72595792898 72599987202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_45 : Covered 72599987202 72604181506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_46 : Covered 72604181506 72608375810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_47 : Covered 72608375810 72612570114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
