import GoldbachBand06Common
import GoldbachBand06Shard50_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr50_64 : Covered 94691386370 94695580674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_65 : Covered 94695580674 94699774978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_66 : Covered 94699774978 94703969282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_67 : Covered 94703969282 94708163586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_68 : Covered 94708163586 94712357890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_69 : Covered 94712357890 94716552194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_70 : Covered 94716552194 94720746498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr50_71 : Covered 94720746498 94724940802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r50_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
