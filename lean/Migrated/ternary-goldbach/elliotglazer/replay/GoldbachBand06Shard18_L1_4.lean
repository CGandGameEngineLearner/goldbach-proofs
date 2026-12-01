import GoldbachBand06Common
import GoldbachBand06Shard18_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_32 : Covered 77377299458 77381493762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_33 : Covered 77381493762 77385688066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_34 : Covered 77385688066 77389882370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_35 : Covered 77389882370 77394076674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_36 : Covered 77394076674 77398270978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_37 : Covered 77398270978 77402465282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_38 : Covered 77402465282 77406659586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_39 : Covered 77406659586 77410853890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
