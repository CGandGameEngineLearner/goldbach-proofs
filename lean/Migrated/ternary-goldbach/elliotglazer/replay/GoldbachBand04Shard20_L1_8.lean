import GoldbachBand04Common
import GoldbachBand04Shard20_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr20_64 : Covered 42614907906 42619102210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_65 : Covered 42619102210 42623296514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_66 : Covered 42623296514 42627490818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_67 : Covered 42627490818 42631685122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_68 : Covered 42631685122 42635879426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_69 : Covered 42635879426 42640073730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_70 : Covered 42640073730 42644268034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr20_71 : Covered 42644268034 42648462338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r20_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
