import GoldbachBand06Common
import GoldbachBand06Shard9_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_0 : Covered 72411243522 72415437826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_1 : Covered 72415437826 72419632130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_2 : Covered 72419632130 72423826434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_3 : Covered 72423826434 72428020738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_4 : Covered 72428020738 72432215042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_5 : Covered 72432215042 72436409346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_6 : Covered 72436409346 72440603650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_7 : Covered 72440603650 72444797954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
