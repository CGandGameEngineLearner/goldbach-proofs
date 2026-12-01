import GoldbachBand02Common
import GoldbachBand02Shard10_L0_5
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_40 : Covered 21039408130 21043602434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_41 : Covered 21043602434 21047796738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_42 : Covered 21047796738 21051991042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_43 : Covered 21051991042 21056185346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_44 : Covered 21056185346 21060379650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_45 : Covered 21060379650 21064573954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_46 : Covered 21064573954 21068768258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_47 : Covered 21068768258 21072962562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
