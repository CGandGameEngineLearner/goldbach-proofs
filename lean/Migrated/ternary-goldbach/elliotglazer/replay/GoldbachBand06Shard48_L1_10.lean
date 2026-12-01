import GoldbachBand06Common
import GoldbachBand06Shard48_L0_10
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr48_80 : Covered 93684753410 93688947714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_80 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_81 : Covered 93688947714 93693142018 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_81 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_82 : Covered 93693142018 93697336322 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_82 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_83 : Covered 93697336322 93701530626 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_83 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_84 : Covered 93701530626 93705724930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_84 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_85 : Covered 93705724930 93709919234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_85 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_86 : Covered 93709919234 93714113538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_86 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_87 : Covered 93714113538 93718307842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_87 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
