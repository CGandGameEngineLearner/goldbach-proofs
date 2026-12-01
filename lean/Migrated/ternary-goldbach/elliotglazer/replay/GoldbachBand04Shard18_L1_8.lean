import GoldbachBand04Common
import GoldbachBand04Shard18_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_64 : Covered 41541166082 41545360386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_65 : Covered 41545360386 41549554690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_66 : Covered 41549554690 41553748994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_67 : Covered 41553748994 41557943298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_68 : Covered 41557943298 41562137602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_69 : Covered 41562137602 41566331906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_70 : Covered 41566331906 41570526210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_71 : Covered 41570526210 41574720514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
