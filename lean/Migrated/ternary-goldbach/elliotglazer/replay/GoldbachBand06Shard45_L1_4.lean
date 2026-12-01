import GoldbachBand06Common
import GoldbachBand06Shard45_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr45_32 : Covered 91872814082 91877008386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_33 : Covered 91877008386 91881202690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_34 : Covered 91881202690 91885396994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_35 : Covered 91885396994 91889591298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_36 : Covered 91889591298 91893785602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_37 : Covered 91893785602 91897979906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_38 : Covered 91897979906 91902174210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr45_39 : Covered 91902174210 91906368514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r45_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
