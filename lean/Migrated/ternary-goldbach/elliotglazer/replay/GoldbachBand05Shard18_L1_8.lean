import GoldbachBand05Common
import GoldbachBand05Shard18_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_64 : Covered 56036680706 56040875010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_65 : Covered 56040875010 56045069314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_66 : Covered 56045069314 56049263618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_67 : Covered 56049263618 56053457922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_68 : Covered 56053457922 56057652226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_69 : Covered 56057652226 56061846530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_70 : Covered 56061846530 56066040834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_71 : Covered 56066040834 56070235138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
