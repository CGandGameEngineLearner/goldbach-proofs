import GoldbachBand04Common
import GoldbachBand04Shard22_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr22_64 : Covered 43688649730 43692844034 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_65 : Covered 43692844034 43697038338 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_66 : Covered 43697038338 43701232642 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_67 : Covered 43701232642 43705426946 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_68 : Covered 43705426946 43709621250 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_69 : Covered 43709621250 43713815554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_70 : Covered 43713815554 43718009858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr22_71 : Covered 43718009858 43722204162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r22_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
