import GoldbachBand06Common
import GoldbachBand06Shard19_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr19_64 : Covered 78048388098 78052582402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_65 : Covered 78052582402 78056776706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_66 : Covered 78056776706 78060971010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_67 : Covered 78060971010 78065165314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_68 : Covered 78065165314 78069359618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_69 : Covered 78069359618 78073553922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_70 : Covered 78073553922 78077748226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_71 : Covered 78077748226 78081942530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
