import GoldbachBand06Common
import GoldbachBand06Shard10_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr10_16 : Covered 73015223298 73019417602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_17 : Covered 73019417602 73023611906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_18 : Covered 73023611906 73027806210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_19 : Covered 73027806210 73032000514 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_20 : Covered 73032000514 73036194818 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_21 : Covered 73036194818 73040389122 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_22 : Covered 73040389122 73044583426 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr10_23 : Covered 73044583426 73048777730 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r10_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
