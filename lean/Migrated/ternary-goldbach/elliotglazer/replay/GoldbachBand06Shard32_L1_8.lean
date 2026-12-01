import GoldbachBand06Common
import GoldbachBand06Shard32_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr32_64 : Covered 85027709954 85031904258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_65 : Covered 85031904258 85036098562 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_66 : Covered 85036098562 85040292866 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_67 : Covered 85040292866 85044487170 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_68 : Covered 85044487170 85048681474 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_69 : Covered 85048681474 85052875778 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_70 : Covered 85052875778 85057070082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr32_71 : Covered 85057070082 85061264386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r32_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
