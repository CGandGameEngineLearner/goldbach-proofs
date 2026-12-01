import GoldbachBand06Common
import GoldbachBand06Shard10_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_80 : Covered 73283658754 73287853058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_81 : Covered 73287853058 73292047362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_82 : Covered 73292047362 73296241666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_83 : Covered 73296241666 73300435970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_84 : Covered 73300435970 73304630274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_85 : Covered 73304630274 73308824578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_86 : Covered 73308824578 73313018882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_87 : Covered 73313018882 73317213186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
