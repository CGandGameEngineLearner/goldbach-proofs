import GoldbachBand04Common
import GoldbachBand04Shard24_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_64 : Covered 44762391554 44766585858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_65 : Covered 44766585858 44770780162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_66 : Covered 44770780162 44774974466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_67 : Covered 44774974466 44779168770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_68 : Covered 44779168770 44783363074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_69 : Covered 44783363074 44787557378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_70 : Covered 44787557378 44791751682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_71 : Covered 44791751682 44795945986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
