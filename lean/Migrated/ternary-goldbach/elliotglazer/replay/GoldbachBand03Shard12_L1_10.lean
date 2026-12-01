import GoldbachBand03Common
import GoldbachBand03Shard12_L0_10
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_80 : Covered 28723373058 28727567362 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_81 : Covered 28727567362 28731761666 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_82 : Covered 28731761666 28735955970 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_83 : Covered 28735955970 28740150274 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_84 : Covered 28740150274 28744344578 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_85 : Covered 28744344578 28748538882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_86 : Covered 28748538882 28752733186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_87 : Covered 28752733186 28756927490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
