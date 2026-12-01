import GoldbachBand06Common
import GoldbachBand06Shard12_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr12_80 : Covered 74357400578 74361594882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_81 : Covered 74361594882 74365789186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_82 : Covered 74365789186 74369983490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_83 : Covered 74369983490 74374177794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_84 : Covered 74374177794 74378372098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_85 : Covered 74378372098 74382566402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_86 : Covered 74382566402 74386760706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr12_87 : Covered 74386760706 74390955010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r12_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
