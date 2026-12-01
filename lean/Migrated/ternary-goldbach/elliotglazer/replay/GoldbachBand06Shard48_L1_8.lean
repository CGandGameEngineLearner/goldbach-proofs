import GoldbachBand06Common
import GoldbachBand06Shard48_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr48_64 : Covered 93617644546 93621838850 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_65 : Covered 93621838850 93626033154 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_66 : Covered 93626033154 93630227458 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_67 : Covered 93630227458 93634421762 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_68 : Covered 93634421762 93638616066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_69 : Covered 93638616066 93642810370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_70 : Covered 93642810370 93647004674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_71 : Covered 93647004674 93651198978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
