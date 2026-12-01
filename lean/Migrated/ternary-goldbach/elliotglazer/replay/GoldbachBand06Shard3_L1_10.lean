import GoldbachBand06Common
import GoldbachBand06Shard3_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_80 : Covered 69525562370 69529756674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_81 : Covered 69529756674 69533950978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_82 : Covered 69533950978 69538145282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_83 : Covered 69538145282 69542339586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_84 : Covered 69542339586 69546533890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_85 : Covered 69546533890 69550728194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_86 : Covered 69550728194 69554922498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_87 : Covered 69554922498 69559116802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
