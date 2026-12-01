import GoldbachBand06Common
import GoldbachBand06Shard18_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_64 : Covered 77511517186 77515711490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_65 : Covered 77515711490 77519905794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_66 : Covered 77519905794 77524100098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_67 : Covered 77524100098 77528294402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_68 : Covered 77528294402 77532488706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_69 : Covered 77532488706 77536683010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_70 : Covered 77536683010 77540877314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_71 : Covered 77540877314 77545071618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
