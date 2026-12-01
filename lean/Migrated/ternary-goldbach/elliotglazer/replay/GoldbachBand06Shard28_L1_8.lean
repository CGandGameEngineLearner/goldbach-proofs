import GoldbachBand06Common
import GoldbachBand06Shard28_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr28_64 : Covered 82880226306 82884420610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_65 : Covered 82884420610 82888614914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_66 : Covered 82888614914 82892809218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_67 : Covered 82892809218 82897003522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_68 : Covered 82897003522 82901197826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_69 : Covered 82901197826 82905392130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_70 : Covered 82905392130 82909586434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr28_71 : Covered 82909586434 82913780738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r28_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
