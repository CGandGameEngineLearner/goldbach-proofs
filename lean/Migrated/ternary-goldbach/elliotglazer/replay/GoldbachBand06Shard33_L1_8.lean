import GoldbachBand06Common
import GoldbachBand06Shard33_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr33_64 : Covered 85564580866 85568775170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_65 : Covered 85568775170 85572969474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_66 : Covered 85572969474 85577163778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_67 : Covered 85577163778 85581358082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_68 : Covered 85581358082 85585552386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_69 : Covered 85585552386 85589746690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_70 : Covered 85589746690 85593940994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr33_71 : Covered 85593940994 85598135298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r33_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
